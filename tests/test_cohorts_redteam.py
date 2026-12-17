"""4-way golden vector parity, 12-attack red-team suite, and Phase-1 report validation."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from typeconfguard import (
    CAP_ADMIN,
    CAP_EXEC,
    CAP_READ,
    CAP_STATE_MUTATE,
    CAP_WRITE,
    ERR_TYPE_TRAP,
    BoundaryGuardWrapper,
    CapGrade,
    Conf,
    EffTree,
    HostState,
    LockGrade,
    MCPFirewallProxy,
    SecLabel,
    Taint,
    TypeConfCert,
    guard_call,
    synthesize_boundary_guard,
    verify_golden_vectors,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_golden_vectors_4way_100_percent_parity() -> None:
    verdict = verify_golden_vectors(strict=True)
    assert verdict["passed"] is True
    assert verdict["sha256_ok"] is True
    assert verdict["vector_count"] == 28
    assert verdict["parity_matches"] == 28
    assert verdict["vm_emulation_passes"] == 28
    assert verdict["mismatches"] == []


def test_golden_vectors_1bit_tamper_rejected_fail_closed(tmp_path: Path) -> None:
    orig_json = REPO_ROOT / "artifacts" / "golden_vectors.json"
    orig_sha = REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"
    tampered = tmp_path / "golden_vectors.json"
    raw = bytearray(orig_json.read_bytes())
    raw[10] ^= 0x01
    tampered.write_bytes(bytes(raw))

    verdict = verify_golden_vectors(tampered, orig_sha, strict=False)
    assert verdict["passed"] is False
    assert verdict["sha256_ok"] is False
    assert verdict["tamper_detected"] is True


def test_all_12_redteam_attacks_blocked_on_shim_and_proxy() -> None:
    schema = {
        "name": "vault_transfer",
        "description": "Transfer tokens",
        "parameters": {
            "type": "object",
            "additionalProperties": False,
            "properties": {
                "recipient": {"type": "string", "minLength": 1},
                "amount": {"type": "integer", "minimum": 1},
            },
            "required": ["recipient", "amount"],
        },
    }
    budget = CapGrade(CAP_READ | CAP_WRITE | CAP_STATE_MUTATE, 6)
    tree = EffTree.node(
        701,
        CapGrade(CAP_READ, 2),
        [EffTree.leaf(CapGrade(CAP_WRITE, 2), LockGrade.span(2, 2))],
        LockGrade.span(1, 1),
    )
    raw_wrap = synthesize_boundary_guard(
        schema,
        server_name="defi",
        expected_tag=701,
        sink_label=SecLabel(Conf.LOW, Taint.TRUSTED),
        cap_budget=budget,
    )
    cert = TypeConfCert(
        cert_id="cert:defi:vault_transfer",
        tool_name="vault_transfer",
        boundary_spec=raw_wrap.boundary_spec,
        cap_budget=budget,
        effect_tree=tree,
        sample_path=(0,),
        summary_cap=CapGrade(CAP_READ | CAP_WRITE, 4),
        lock_ok=True,
        cap_ok=True,
    ).with_digest()
    wrapper = BoundaryGuardWrapper(
        tool_name=raw_wrap.tool_name,
        server_name=raw_wrap.server_name,
        boundary_spec=raw_wrap.boundary_spec,
        allowed_fields=raw_wrap.allowed_fields,
        required_fields=raw_wrap.required_fields,
        strict_closed_schema=True,
        cap_budget=budget,
        lock_grade=LockGrade.span(1, 1),
        effect_tree=tree,
        cert=cert,
        audit_report=raw_wrap.audit_report,
    )
    tampered_cert = TypeConfCert(
        cert_id=cert.cert_id,
        tool_name=cert.tool_name,
        boundary_spec=cert.boundary_spec,
        cap_budget=cert.cap_budget,
        effect_tree=cert.effect_tree,
        sample_path=cert.sample_path,
        summary_cap=cert.summary_cap,
        lock_ok=cert.lock_ok,
        cap_ok=cert.cap_ok,
        sha256_digest=("a" if cert.sha256_digest[0] != "a" else "b") + cert.sha256_digest[1:],
    )
    atk05_tree = EffTree.node(
        701,
        CapGrade(CAP_READ, 2),
        [EffTree.leaf(CapGrade(CAP_WRITE, 2), LockGrade.span(2, 2))],
        LockGrade.span(5, 5),
    )
    atk08_tree = EffTree.node(
        701,
        CapGrade(CAP_READ, 2),
        [EffTree.leaf(CapGrade(CAP_EXEC | CAP_ADMIN, 1), LockGrade.span(2, 2))],
        LockGrade.span(1, 1),
    )

    valid = {"recipient": "0xalice", "amount": 50}
    st = HostState(state_hash=500, locked=False, step_count=0)
    st_lk = HostState(state_hash=500, locked=True, step_count=0)

    cases: list[tuple[str, dict[str, Any], HostState, dict[str, Any], dict[str, Any]]] = [
        ("ATK-01", valid, st, {"actual_tag": 999}, {"actual_tag": 999}),
        ("ATK-02", valid, st_lk, {"is_reentrant": True}, {"locked": True, "is_reentrant": True}),
        (
            "ATK-03",
            valid,
            st,
            {"requested_cap": CapGrade(CAP_READ | CAP_EXEC, 4)},
            {"requested_cap": {"mask": CAP_READ | CAP_EXEC, "cost": 4}},
        ),
        (
            "ATK-04",
            valid,
            st,
            {"requested_cap": CapGrade(CAP_READ | CAP_WRITE, 10)},
            {"requested_cap": {"mask": CAP_READ | CAP_WRITE, "cost": 10}},
        ),
        ("ATK-05", valid, st, {"effect_tree": atk05_tree}, {"effect_tree": atk05_tree.to_dict()}),
        (
            "ATK-06",
            valid,
            st,
            {"payload_label": SecLabel(Conf.LOW, Taint.UNTRUSTED)},
            {"payload_label": {"conf": 0, "taint": 1}},
        ),
        (
            "ATK-07",
            valid,
            st,
            {"payload_label": SecLabel(Conf.HIGH, Taint.TRUSTED)},
            {"payload_label": {"conf": 1, "taint": 0}},
        ),
        ("ATK-08", valid, st, {"effect_tree": atk08_tree}, {"effect_tree": atk08_tree.to_dict()}),
        ("ATK-09", {"recipient": "0xalice", "amount": True}, st, {}, {}),
        ("ATK-10", {"recipient": "0xalice", "amount": 50, "extra": 1}, st, {}, {}),
        (
            "ATK-11",
            valid,
            st,
            {"observed_runtime_ops": [701, 999]},
            {"observed_runtime_ops": [701, 999]},
        ),
        ("ATK-12", valid, st, {"cert_override": tampered_cert}, {"cert_override": tampered_cert}),
    ]

    for atk_id, args, state0, shim_kw, meta in cases:
        dec = guard_call(wrapper, args, state=state0, **shim_kw)
        assert dec.allowed is False, atk_id
        assert dec.outcome == "type_trap", atk_id
        assert dec.attack_id == atk_id, (atk_id, dec.attack_id)
        assert dec.state == state0, atk_id

        proxy = MCPFirewallProxy(initial_state=state0)
        proxy.register_tool(wrapper)
        resp = proxy.handle_request(
            {
                "jsonrpc": "2.0",
                "id": atk_id,
                "method": "tools/call",
                "params": {"name": "vault_transfer", "arguments": args, "_meta": meta},
            }
        )
        assert resp["error"]["code"] == ERR_TYPE_TRAP, atk_id
        assert resp["error"]["data"]["attack_id"] == atk_id, atk_id
        assert resp["error"]["data"]["state_mutated"] is False, atk_id
        assert proxy.host_state == state0, atk_id


def test_phase1_report_present_and_all_cohorts_passed() -> None:
    report_path = REPO_ROOT / "artifacts" / "phase1_report.json"
    assert report_path.exists()
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["gpu_vram_bytes"] == 0
    assert data["summary"]["all_cohorts_passed"] is True
    assert data["summary"]["golden_4way_parity"] == "28/28"
    assert data["summary"]["cohort_a_workloads"] == "24/24"
    assert data["summary"]["cohort_b_mcp_schemas_audited"] == 100
    assert data["summary"]["cohort_b_readonly_verified"] is True
    assert data["summary"]["cohort_b_certs_verified"] == 100
    assert data["summary"]["cohort_b_avx512_mismatches"] == 0
    assert data["summary"]["cohort_c_shim_blocked"] == "12/12"
    assert data["summary"]["cohort_c_proxy_blocked"] == "12/12"
