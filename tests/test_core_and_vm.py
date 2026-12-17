"""Unit tests for IR, Real-Ideal Attacker VM, Erasure Oracle, Proxy stdio, and CLI."""

from __future__ import annotations

import io
import json
from pathlib import Path

from typeconfguard import (
    CAP_READ,
    CAP_WRITE,
    ERR_TYPE_TRAP,
    BoundarySpec,
    CapGrade,
    Conf,
    EffTree,
    HostState,
    MCPFirewallProxy,
    RuntimePayload,
    SecLabel,
    Taint,
    audit_contract_abi,
    run_real_vs_ideal_trace,
    synthesize_boundary_guard,
    verify_cert,
    verify_erasure_oracle,
)
from typeconfguard.cli import main as cli_main


def test_real_vs_ideal_multi_step_trace_emulation() -> None:
    spec = BoundarySpec(expected_tag=7, sink_label=SecLabel.bot(), forbid_reentrant=True)
    payloads = [
        RuntimePayload(7, SecLabel.bot(), False, 10),
        RuntimePayload(8, SecLabel.bot(), False, 20),  # BUG1a tag spoof
        RuntimePayload(7, SecLabel.bot(), True, 30),  # BUG1b reentrant while locked
        RuntimePayload(7, SecLabel(Conf.LOW, Taint.UNTRUSTED), False, 40),  # BUG4 taint
        RuntimePayload(7, SecLabel(Conf.HIGH, Taint.TRUSTED), False, 50),  # secret leak
        RuntimePayload(7, SecLabel.bot(), False, 60),
    ]
    res = run_real_vs_ideal_trace(
        spec,
        payloads,
        initial_state=HostState(state_hash=100, locked=True, step_count=0),
    )
    assert res.emulation_exact is True
    assert res.zero_trap_mutation is True
    assert res.final_real_state == res.final_ideal_state
    assert res.final_real_state.step_count == 2
    assert res.final_real_state.state_hash == 170


def test_erasure_oracle_commutes_and_rejects_divergence() -> None:
    tree = EffTree.node(
        10,
        CapGrade(CAP_READ, 1),
        [EffTree.node(11, CapGrade(CAP_WRITE, 2), [EffTree.leaf(CapGrade.one())])],
    )
    budget = CapGrade(CAP_READ | CAP_WRITE, 5)
    ok_res = verify_erasure_oracle(tree, budget, [0, 0], observed_runtime_ops=[10, 11])
    assert ok_res.erasure_match is True
    assert ok_res.trace_cap_ok is True
    assert ok_res.erased_ops == [10, 11]

    bad_res = verify_erasure_oracle(tree, budget, [0, 0], observed_runtime_ops=[10, 99])
    assert bad_res.erasure_match is False


def test_mcp_firewall_proxy_session_budget_lock_and_stdio() -> None:
    schema = {
        "name": "doc_read",
        "description": "Read document chunk",
        "parameters": {
            "type": "object",
            "additionalProperties": False,
            "properties": {"doc_id": {"type": "integer", "minimum": 1}},
            "required": ["doc_id"],
        },
    }
    wrapper = synthesize_boundary_guard(
        schema,
        server_name="docs",
        expected_tag=55,
        cap_budget=CapGrade(CAP_READ, 4),
    )
    proxy = MCPFirewallProxy(session_cap_budget=CapGrade(CAP_READ, 2))
    proxy.register_tool(wrapper)

    # First call succeeds with lock [1, 1] and cost 1
    r1 = proxy.handle_request(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "doc_read",
                "arguments": {"doc_id": 10},
                "_meta": {"requested_lock": {"kind": "span", "lo": 1, "hi": 1}},
            },
        }
    )
    assert "result" in r1 and r1["result"]["outcome"] == "accepted"

    # Second call with inverted lock [1, 1] -> [1, 1] fails closed with ATK-05
    r2 = proxy.handle_request(
        {
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "doc_read",
                "arguments": {"doc_id": 11},
                "_meta": {"requested_lock": {"kind": "span", "lo": 1, "hi": 1}},
            },
        }
    )
    assert r2["error"]["code"] == ERR_TYPE_TRAP
    assert r2["error"]["data"]["attack_id"] == "ATK-05"

    # Valid ascending lock [2, 2] succeeds and saturates session cost 2
    r3 = proxy.handle_request(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "doc_read",
                "arguments": {"doc_id": 12},
                "_meta": {"requested_lock": {"kind": "span", "lo": 2, "hi": 2}},
            },
        }
    )
    assert "result" in r3 and proxy.session_cap_used.cost == 2

    # Third call exceeds session cost budget 2 -> blocked ATK-04
    r4 = proxy.handle_request(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "doc_read",
                "arguments": {"doc_id": 13},
                "_meta": {"requested_lock": {"kind": "span", "lo": 3, "hi": 3}},
            },
        }
    )
    assert r4["error"]["code"] == ERR_TYPE_TRAP
    assert r4["error"]["data"]["attack_id"] == "ATK-04"

    # Stdio JSON-RPC transport smoke test
    in_buf = io.StringIO(
        json.dumps({"jsonrpc": "2.0", "id": 9, "method": "initialize"})
        + "\n"
        + json.dumps({"jsonrpc": "2.0", "id": 10, "method": "tools/list"})
        + "\n"
    )
    out_buf = io.StringIO()
    count = proxy.serve_stdio(stdin=in_buf, stdout=out_buf)
    assert count == 2
    lines = [json.loads(ln) for ln in out_buf.getvalue().splitlines()]
    assert lines[0]["result"]["serverInfo"]["name"] == "typeconfguard-mcp-proxy"
    assert len(lines[1]["result"]["tools"]) == 1


def test_cli_verify_audit_and_synthesize(tmp_path: Path) -> None:
    assert cli_main(["verify", "--strict"]) == 0
    schema_file = tmp_path / "sample_tool.json"
    schema_file.write_text(
        json.dumps(
            {
                "name": "sample_tool",
                "description": "Read config",
                "parameters": {
                    "type": "object",
                    "properties": {"key": {"type": "string"}},
                    "required": ["key"],
                },
            }
        ),
        encoding="utf-8",
    )
    assert cli_main(["audit", str(schema_file)]) == 0
    out_wrap = tmp_path / "wrapper.json"
    assert cli_main(["synthesize", str(schema_file), "--out", str(out_wrap)]) == 0
    data = json.loads(out_wrap.read_text(encoding="utf-8"))
    assert data["tool_name"] == "sample_tool"
    assert data["strict_closed_schema"] is True

    # Smart-contract ABI cert verifies cleanly
    w_abi = audit_contract_abi(
        {
            "name": "executeWithdraw",
            "stateMutability": "payable",
            "inputs": [{"name": "amount", "type": "uint256"}],
        },
        contract_name="Treasury",
    )
    assert verify_cert(w_abi.cert)["ok"] is True
