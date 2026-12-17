"""Run all three 0 B-GPU TypeConfGuard v1.0.0 benchmark cohorts and emit phase1_report.json.

Cohort A: 100% 4-way bit-exact parity (Lean 4.37.0 <-> C++20/AVX-512F DLL <->
          Python/Z3 <-> Live Small-Step Attacker VM & Ungraded Erasure Oracle) +
          24 structured MCP/smart-contract/graded-effect/lock-order benchmarks +
          live Lean 4.37.0 certificate emission round-trip.
Cohort B: Strictly read-only Channel-1 audit of all live local Antigravity MCP JSON
          schemas (0 writes verified by pre/post stat snapshots) + quiescent
          Ryzen 7 9800X3D C++20/AVX-512F batch throughput vs. Pure-Python.
Cohort C: 12/12 adversarial red-team attacks (ATK-01..ATK-12) blocked fail-closed
          across BOTH drop-in shim (`guard_call`) and `MCPFirewallProxy`.
"""

from __future__ import annotations

import ctypes
import json
import os
import platform
import random
import statistics
import tempfile
import time
from collections import Counter
from pathlib import Path
from typing import Any

from typeconfguard import (
    CAP_ADMIN,
    CAP_EXEC,
    CAP_NET,
    CAP_READ,
    CAP_STATE_MUTATE,
    CAP_WRITE,
    ERR_TYPE_TRAP,
    BoundarySpec,
    CapGrade,
    Conf,
    EffTree,
    HostState,
    LockGrade,
    MCPFirewallProxy,
    RuntimePayload,
    SecLabel,
    Taint,
    TypeConfCert,
    audit_contract_abi,
    audit_mcp_directory,
    certify_effect_tree,
    emit_lean_certificate,
    get_native_core,
    guard_call,
    run_real_vs_ideal_trace,
    synthesize_boundary_guard,
    verify_cert,
    verify_erasure_oracle,
    verify_golden_vectors,
    verify_lean_certificate_source,
)
from typeconfguard.effect_checker import z3_verify_vector
from typeconfguard.ir import pack_boundary_flags


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _resolve_mcp_dir() -> Path:
    env_dir = os.environ.get("TYPECONFGUARD_MCP_DIR")
    if env_dir:
        return Path(env_dir)
    return Path.home() / ".gemini" / "antigravity" / "mcp"


def _run_cohort_a() -> dict[str, Any]:
    golden = verify_golden_vectors(strict=True)
    core = get_native_core()
    workloads: list[dict[str, Any]] = []

    def _rec(wid: str, group: str, desc: str, passed: bool, detail: str) -> None:
        workloads.append(
            {
                "id": wid,
                "group": group,
                "description": desc,
                "passed": passed,
                "detail": detail,
            }
        )

    # --- Group 1: 8 MCP Tool-Boundary Type-Confusion & Confused-Deputy Benchmarks ---
    search_schema = {
        "name": "hippo_search",
        "description": "Read-only semantic retrieval",
        "parameters": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "minLength": 1},
                "top_k": {"type": "integer", "minimum": 1, "maximum": 50},
                "filter": {"anyOf": [{"type": "string"}, {"type": "integer"}]},
            },
            "required": ["query", "top_k"],
        },
    }
    w_search = synthesize_boundary_guard(
        search_schema,
        server_name="hippo",
        expected_tag=101,
        sink_label=SecLabel(Conf.LOW, Taint.TRUSTED),
        cap_budget=CapGrade(CAP_READ | CAP_NET, 6),
    )

    d1 = guard_call(w_search, {"query": "lattice", "top_k": 5}, actual_tag=101)
    _rec(
        "MCP-01",
        "mcp_boundary",
        "Valid strict MCP read call admitted",
        d1.allowed,
        str(d1.outcome),
    )

    st_init = HostState(state_hash=10, locked=False, step_count=3)
    d2 = guard_call(w_search, {"query": "lattice", "top_k": 5}, state=st_init, actual_tag=999)
    _rec(
        "MCP-02",
        "mcp_boundary",
        "BUG1a confused-deputy spoofed tag traps with zero state mutation",
        (not d2.allowed) and d2.attack_id == "ATK-01" and d2.state == st_init,
        f"attack={d2.attack_id}",
    )

    d3 = guard_call(
        w_search,
        {"query": "lattice", "top_k": 5},
        state=st_init,
        payload_label=SecLabel(Conf.LOW, Taint.UNTRUSTED),
    )
    _rec(
        "MCP-03",
        "mcp_boundary",
        "BUG4 untrusted MCP payload blocked from trusted sink",
        (not d3.allowed) and d3.attack_id == "ATK-06" and d3.state == st_init,
        f"attack={d3.attack_id}",
    )

    d4 = guard_call(
        w_search,
        {"query": "secret", "top_k": 1},
        state=st_init,
        payload_label=SecLabel(Conf.HIGH, Taint.TRUSTED),
    )
    _rec(
        "MCP-04",
        "mcp_boundary",
        "High-conf secret exfiltration to low-conf sink blocked",
        (not d4.allowed) and d4.attack_id == "ATK-07" and d4.state == st_init,
        f"attack={d4.attack_id}",
    )

    d5 = guard_call(
        w_search,
        {"query": "ok", "top_k": 3, "__proto__": {"admin": True}},
        state=st_init,
    )
    _rec(
        "MCP-05",
        "mcp_boundary",
        "Undeclared additionalProperties smuggling blocked fail-closed",
        (not d5.allowed) and d5.attack_id == "ATK-10" and d5.state == st_init,
        f"attack={d5.attack_id}",
    )

    d6 = guard_call(w_search, {"query": "ok", "top_k": True}, state=st_init)
    _rec(
        "MCP-06",
        "mcp_boundary",
        "Python bool-as-int coercion (True for top_k) blocked fail-closed",
        (not d6.allowed) and d6.attack_id == "ATK-09" and d6.state == st_init,
        f"attack={d6.attack_id}",
    )

    d7 = guard_call(w_search, {"query": "ok", "top_k": "5"}, state=st_init)
    _rec(
        "MCP-07",
        "mcp_boundary",
        "Numeric string coercion ('5' for integer top_k) blocked fail-closed",
        (not d7.allowed) and d7.attack_id == "ATK-09" and d7.state == st_init,
        f"attack={d7.attack_id}",
    )

    d8_ok = guard_call(w_search, {"query": "ok", "top_k": 2, "filter": "math"})
    d8_bad = guard_call(w_search, {"query": "ok", "top_k": 2, "filter": 3.14})
    _rec(
        "MCP-08",
        "mcp_boundary",
        "Strict tagged anyOf admits valid branch and rejects uncertified float",
        d8_ok.allowed and (not d8_bad.allowed),
        f"ok={d8_ok.allowed},bad={d8_bad.allowed}",
    )

    # --- Group 2: 6 Smart-Contract Reentrancy & Callback-Isolation Benchmarks ---
    vault_abi = {
        "name": "withdraw",
        "stateMutability": "payable",
        "inputs": [{"name": "amount", "type": "uint256"}],
    }
    w_vault = audit_contract_abi(vault_abi, contract_name="Vault")
    v_state = HostState(state_hash=5000, locked=False, step_count=0)

    sc1 = guard_call(w_vault, {"amount": 250}, state=v_state)
    _rec(
        "SC-01",
        "smart_contract",
        "ABI-synthesized Vault.withdraw valid non-reentrant call admitted",
        sc1.allowed and sc1.state.step_count == 1,
        f"steps={sc1.state.step_count}",
    )

    locked_vault = HostState(state_hash=5000, locked=True, step_count=1)
    sc2 = guard_call(w_vault, {"amount": 9999}, state=locked_vault, is_reentrant=True)
    _rec(
        "SC-02",
        "smart_contract",
        "BUG1b Vault.withdraw reentrant callback while locked=True trapped fail-closed",
        (not sc2.allowed) and sc2.attack_id == "ATK-02" and sc2.state == locked_vault,
        f"attack={sc2.attack_id}",
    )

    tag_v = w_vault.boundary_spec.expected_tag
    trace_res = run_real_vs_ideal_trace(
        w_vault.boundary_spec,
        [
            RuntimePayload(tag_v, SecLabel.bot(), False, 100),
            RuntimePayload(tag_v, SecLabel.bot(), True, 999),
            RuntimePayload(tag_v + 1, SecLabel.bot(), False, 50),
            RuntimePayload(tag_v, SecLabel(Conf.LOW, Taint.UNTRUSTED), False, 77),
            RuntimePayload(tag_v, SecLabel.bot(), False, 200),
        ],
        initial_state=HostState(state_hash=1000, locked=True, step_count=0),
    )
    accepted_cnt = sum(1 for o in trace_res.real_outcomes if o.kind == "accepted")
    _rec(
        "SC-03",
        "smart_contract",
        "5-step adversarial real-vs-ideal contract trace achieves exact emulation",
        trace_res.emulation_exact and trace_res.zero_trap_mutation and accepted_cnt == 2,
        f"exact={trace_res.emulation_exact},accepted={accepted_cnt}",
    )

    sc4 = guard_call(w_vault, {"amount": -1}, state=v_state)
    _rec(
        "SC-04",
        "smart_contract",
        "ABI uint256 negative integer underflow rejected fail-closed",
        (not sc4.allowed) and sc4.state == v_state,
        f"reason={sc4.reason}",
    )

    view_abi = {
        "name": "balanceOf",
        "stateMutability": "view",
        "inputs": [{"name": "account", "type": "address"}],
    }
    w_view_base = audit_contract_abi(view_abi, contract_name="Vault")
    w_view = synthesize_boundary_guard(
        {
            "name": "balanceOf",
            "parameters": {
                "type": "object",
                "properties": {"account": {"type": "string"}},
                "required": ["account"],
            },
        },
        server_name="Vault",
        expected_tag=w_view_base.boundary_spec.expected_tag,
        forbid_reentrant=False,
    )
    sc5 = guard_call(w_view, {"account": "0xabc"}, state=locked_vault, is_reentrant=True)
    _rec(
        "SC-05",
        "smart_contract",
        "Read-only view callback with forbid_reentrant=False admitted safely",
        sc5.allowed,
        f"outcome={sc5.outcome}",
    )

    gov_abi = {
        "name": "executeProposal",
        "stateMutability": "nonpayable",
        "inputs": [{"name": "proposalId", "type": "uint256"}],
    }
    w_gov = audit_contract_abi(gov_abi, contract_name="Governance")
    sc6 = guard_call(
        w_gov,
        {"proposalId": 7},
        state=v_state,
        payload_label=SecLabel(Conf.LOW, Taint.UNTRUSTED),
    )
    _rec(
        "SC-06",
        "smart_contract",
        "Untrusted delegatecall payload blocked at Governance.executeProposal boundary",
        (not sc6.allowed) and sc6.attack_id == "ATK-06" and sc6.state == v_state,
        f"attack={sc6.attack_id}",
    )

    # --- Group 3: 6 Flexibly Graded Effect-Tree & Residual-Leaf Benchmarks ---
    witness_tree = EffTree.node(
        101,
        CapGrade(0x01, 2),
        [
            EffTree.node(
                102,
                CapGrade(0x02, 3),
                [
                    EffTree.node(
                        103,
                        CapGrade(0x04, 3),
                        [EffTree.leaf(CapGrade(0x02, 2), LockGrade.span(6, 6))],
                        LockGrade.span(4, 5),
                    )
                ],
                LockGrade.span(2, 3),
            ),
            EffTree.node(
                104,
                CapGrade(0x01, 1),
                [EffTree.leaf(CapGrade(0x04, 4), LockGrade.span(5, 7))],
                LockGrade.span(2, 2),
            ),
        ],
        LockGrade.span(1, 1),
    )
    budget_10 = CapGrade(0x07, 10)
    chk1 = certify_effect_tree(budget_10, witness_tree)
    er1 = verify_erasure_oracle(witness_tree, budget_10, [0, 0, 0])
    z1 = z3_verify_vector(BoundarySpec(1), False, RuntimePayload(1), budget_10, witness_tree)
    _rec(
        "EFF-01",
        "graded_effect_tree",
        "3-step branching EffTree with residual leaves certified + erasure commutes",
        (
            chk1.overall_ok
            and er1.erasure_match
            and er1.erased_ops == [101, 102, 103]
            and z1["cap_ok"]
        ),
        f"summary=0x{chk1.summary.mask:x}/{chk1.summary.cost}",
    )

    t_bug2 = EffTree.node(
        1,
        CapGrade(CAP_READ, 3),
        [EffTree.node(2, CapGrade(CAP_EXEC, 5), [EffTree.leaf(CapGrade.one())])],
    )
    chk2 = certify_effect_tree(CapGrade(CAP_READ | CAP_WRITE, 6), t_bug2)
    _rec(
        "EFF-02",
        "graded_effect_tree",
        "BUG2 composed READ(3)·EXEC(5) breaches READ|WRITE(6) across Python+C++20",
        (not chk2.cap_ok) and chk2.summary == CapGrade(CAP_READ | CAP_EXEC, 8),
        f"summary=0x{chk2.summary.mask:x}/{chk2.summary.cost}",
    )

    t_bug5 = EffTree.node(10, CapGrade(CAP_READ, 1), [EffTree.leaf(CapGrade(0x08, 2))])
    chk3 = certify_effect_tree(CapGrade(CAP_READ, 5), t_bug5)
    _rec(
        "EFF-03",
        "graded_effect_tree",
        "BUG5 hidden residual leaf 0x08 caught against READ(0x01) budget",
        (not chk3.cap_ok) and chk3.summary == CapGrade(0x09, 3),
        f"summary=0x{chk3.summary.mask:x}/{chk3.summary.cost}",
    )

    t_res_cost = EffTree.node(10, CapGrade(CAP_READ, 2), [EffTree.leaf(CapGrade(CAP_WRITE, 5))])
    chk4 = certify_effect_tree(CapGrade(CAP_READ | CAP_WRITE, 6), t_res_cost)
    _rec(
        "EFF-04",
        "graded_effect_tree",
        "Residual leaf cost overflow (2 + 5 = 7 > 6) caught fail-closed",
        (not chk4.cap_ok) and chk4.summary.cost == 7,
        f"cost={chk4.summary.cost}",
    )

    hi_mask = (1 << 63) | CAP_READ
    hi_budget = CapGrade((1 << 63) | 0x07, 10)
    t_hi64 = EffTree.node(
        50,
        CapGrade(hi_mask, 3),
        [EffTree.node(51, CapGrade(CAP_WRITE, 4), [EffTree.leaf(CapGrade(CAP_EXEC, 2))])],
    )
    chk5 = certify_effect_tree(hi_budget, t_hi64)
    z5 = z3_verify_vector(BoundarySpec(1), False, RuntimePayload(1), hi_budget, t_hi64)
    _rec(
        "EFF-05",
        "graded_effect_tree",
        "Full 64-bit bit-63 CapGrade tree agrees bit-exact across C++20/Python/Z3",
        chk5.overall_ok and z5["cap_ok"] and chk5.summary.mask == ((1 << 63) | 0x07),
        f"mask=0x{chk5.summary.mask:016x}",
    )

    t_sib = EffTree.node(
        20,
        CapGrade(0x01, 1),
        [
            EffTree.leaf(CapGrade(0x02, 1)),
            EffTree.node(21, CapGrade(0xFF, 1), [EffTree.leaf(CapGrade.one())]),
        ],
    )
    chk6 = certify_effect_tree(CapGrade(0x03, 10), t_sib)
    er6 = verify_erasure_oracle(t_sib, CapGrade(0x03, 10), [0])
    _rec(
        "EFF-06",
        "graded_effect_tree",
        "Untaken sibling branch 0xFF rejected statically while taken trace erases cleanly",
        (not chk6.cap_ok) and er6.erasure_match and er6.erased_ops == [20],
        f"cap_ok={chk6.cap_ok},erased={er6.erased_ops}",
    )

    # --- Group 4: 4 Multi-Lock Concurrency Deadlock-Freedom Benchmarks ---
    t_lk1 = EffTree.node(
        1,
        CapGrade(0x01, 1),
        [
            EffTree.node(
                2,
                CapGrade(0x01, 1),
                [
                    EffTree.node(
                        3,
                        CapGrade(0x01, 1),
                        [EffTree.leaf(CapGrade(0x01, 1), LockGrade.span(7, 8))],
                        LockGrade.span(5, 6),
                    )
                ],
                LockGrade.span(3, 4),
            )
        ],
        LockGrade.span(1, 2),
    )
    lk1 = certify_effect_tree(CapGrade(0x01, 10), t_lk1)
    _rec(
        "LOCK-01",
        "lock_order",
        "4-stage strictly ascending lock chain [1,2]->[3,4]->[5,6]->[7,8] certified",
        lk1.overall_ok,
        f"lock_ok={lk1.lock_ok}",
    )

    t_lk2 = EffTree.node(
        1,
        CapGrade(0x01, 1),
        [EffTree.node(2, CapGrade(0x01, 1), [EffTree.leaf(CapGrade.one())], LockGrade.span(2, 2))],
        LockGrade.span(5, 5),
    )
    lk2 = certify_effect_tree(CapGrade(0x01, 10), t_lk2)
    _rec(
        "LOCK-02",
        "lock_order",
        "BUG3 AB-BA lock inversion [5,5] -> [2,2] rejected fail-closed",
        (not lk2.lock_ok) and lk2.cap_ok,
        f"lock_ok={lk2.lock_ok}",
    )

    t_lk3 = EffTree.node(
        1,
        CapGrade(0x01, 1),
        [
            EffTree.node(
                2,
                CapGrade(0x01, 1),
                [EffTree.leaf(CapGrade.one(), LockGrade.span(0, 0))],
                LockGrade.span(3, 4),
            )
        ],
        LockGrade.span(1, 2),
    )
    lk3 = certify_effect_tree(CapGrade(0x01, 10), t_lk3)
    _rec(
        "LOCK-03",
        "lock_order",
        "3-lock deadlock cycle [1,2] -> [3,4] -> residual [0,0] rejected",
        not lk3.lock_ok,
        f"lock_ok={lk3.lock_ok}",
    )

    t_lk4a = EffTree.node(
        1,
        CapGrade(0x01, 1),
        [EffTree.leaf(CapGrade.one(), LockGrade.span(2, 2))],
        LockGrade.span(2, 2),
    )
    t_lk4b = EffTree.leaf(CapGrade(0x01, 1), LockGrade.span(4, 2))
    lk4a = certify_effect_tree(CapGrade(0x01, 10), t_lk4a)
    lk4b = certify_effect_tree(CapGrade(0x01, 10), t_lk4b)
    _rec(
        "LOCK-04",
        "lock_order",
        "Self-reacquisition [2,2]->[2,2] and malformed span [4,2] rejected",
        (not lk4a.lock_ok) and (not lk4b.lock_ok),
        f"self={lk4a.lock_ok},malformed={lk4b.lock_ok}",
    )

    # Lean 4.37.0 emitted certificate round-trip check
    lean_src = emit_lean_certificate(w_vault.cert)
    lean_ok, lean_msg = verify_lean_certificate_source(lean_src)

    passed_count = sum(1 for w in workloads if w["passed"])
    return {
        "golden_4way": golden,
        "workload_count": len(workloads),
        "workloads_passed": passed_count,
        "all_workloads_passed": passed_count == len(workloads),
        "avx512f_active": core.has_avx512f(),
        "lean_cert_roundtrip": {
            "tool_name": w_vault.tool_name,
            "cert_digest": w_vault.cert.sha256_digest,
            "kernel_verified": lean_ok,
            "stderr": lean_msg,
        },
        "workloads": workloads,
    }


def _snapshot_tree(root: Path) -> list[tuple[str, int, int]]:
    items: list[tuple[str, int, int]] = []
    for jf in sorted(root.rglob("*.json")):
        st = jf.stat()
        items.append((jf.relative_to(root).as_posix(), st.st_mtime_ns, st.st_size))
    return items


def _benchmark_avx512_vs_python() -> dict[str, Any]:
    core = get_native_core()
    rng = random.Random(20261216)
    batch_sizes = [1024, 8192, 65536]
    results: list[dict[str, Any]] = []

    for n in batch_sizes:
        repeats = 15 if n <= 8192 else 9
        exp_tags = [rng.randint(1, 8) for _ in range(n)]
        act_tags = [exp_tags[i] if (i % 5 != 0) else (exp_tags[i] + 1) for i in range(n)]
        packed_flags: list[int] = []
        specs_py: list[tuple[int, int, int, bool, bool, int, int, int, bool]] = []
        for i in range(n):
            sc = i & 1
            st = (i >> 1) & 1
            fr = (i % 3) != 0
            lk = (i % 4) == 0
            pc = (i >> 2) & 1
            pt = (i >> 3) & 1
            reent = (i % 7) == 0
            spec = BoundarySpec(exp_tags[i], SecLabel(Conf(sc), Taint(st)), fr)
            payload = RuntimePayload(act_tags[i], SecLabel(Conf(pc), Taint(pt)), reent, i)
            packed_flags.append(pack_boundary_flags(spec, lk, payload))
            specs_py.append((exp_tags[i], sc, st, fr, lk, act_tags[i], pc, pt, reent))

        req_masks = [rng.getrandbits(64) & 0x00FF00FF00FF00FF for _ in range(n)]
        bud_masks = [
            req_masks[i] | 0x00FF000000FF00FF if (i % 4 != 0) else (req_masks[i] & 0x0F)
            for i in range(n)
        ]
        req_costs = [rng.randint(0, 500) for _ in range(n)]
        bud_costs = [req_costs[i] + (10 if (i % 3 != 0) else -1) for i in range(n)]
        bud_costs = [max(0, c) for c in bud_costs]

        arr_u64 = ctypes.c_uint64 * n
        arr_u8 = ctypes.c_uint8 * n
        exp_c = arr_u64(*exp_tags)
        act_c = arr_u64(*act_tags)
        flg_c = arr_u64(*packed_flags)
        out_b_c = arr_u8()

        rm_c = arr_u64(*req_masks)
        rc_c = arr_u64(*req_costs)
        bm_c = arr_u64(*bud_masks)
        bc_c = arr_u64(*bud_costs)
        out_p_c = arr_u8()

        # Warmup
        core.check_boundary_batch_raw(exp_c, act_c, flg_c, out_b_c, n)
        core.verify_cap_pom_batch_raw(rm_c, rc_c, bm_c, bc_c, out_p_c, n)

        # C++20/AVX-512F boundary timings
        c_b_times: list[float] = []
        c_b_admitted = 0
        for _ in range(repeats):
            t0 = time.perf_counter()
            c_b_admitted = core.check_boundary_batch_raw(exp_c, act_c, flg_c, out_b_c, n)
            c_b_times.append((time.perf_counter() - t0) * 1000.0)

        # Pure-Python reference boundary timings
        py_b_times: list[float] = []
        py_b_out: list[int] = [0] * n
        for _ in range(repeats):
            t0 = time.perf_counter()
            out_tmp = [
                1 if (at == et and pc <= sc and pt <= st and not (fr and lk and reent)) else 0
                for (et, sc, st, fr, lk, at, pc, pt, reent) in specs_py
            ]
            py_b_times.append((time.perf_counter() - t0) * 1000.0)
            py_b_out = out_tmp

        b_mismatches = sum(1 for i in range(n) if int(out_b_c[i]) != py_b_out[i])

        # C++20/AVX-512F CapGrade POM timings
        c_p_times: list[float] = []
        c_p_passed = 0
        for _ in range(repeats):
            t0 = time.perf_counter()
            c_p_passed = core.verify_cap_pom_batch_raw(rm_c, rc_c, bm_c, bc_c, out_p_c, n)
            c_p_times.append((time.perf_counter() - t0) * 1000.0)

        # Pure-Python reference CapGrade POM timings
        py_p_times: list[float] = []
        py_p_out: list[int] = [0] * n
        for _ in range(repeats):
            t0 = time.perf_counter()
            out_tmp2 = [
                1 if ((rm & ~bm) == 0 and rc <= bc) else 0
                for rm, rc, bm, bc in zip(req_masks, req_costs, bud_masks, bud_costs, strict=True)
            ]
            py_p_times.append((time.perf_counter() - t0) * 1000.0)
            py_p_out = out_tmp2

        p_mismatches = sum(1 for i in range(n) if int(out_p_c[i]) != py_p_out[i])

        med_cb = statistics.median(c_b_times)
        med_pb = statistics.median(py_b_times)
        med_cp = statistics.median(c_p_times)
        med_pp = statistics.median(py_p_times)

        results.append(
            {
                "batch_size": n,
                "repeats": repeats,
                "boundary_avx512_ms": round(med_cb, 5),
                "boundary_python_ms": round(med_pb, 5),
                "boundary_speedup": round(med_pb / med_cb, 2) if med_cb > 0 else 0.0,
                "boundary_mchecks_per_sec": round((n / (med_cb / 1000.0)) / 1e6, 2)
                if med_cb > 0
                else 0.0,
                "boundary_admitted": c_b_admitted,
                "boundary_parity_mismatches": b_mismatches,
                "cap_pom_avx512_ms": round(med_cp, 5),
                "cap_pom_python_ms": round(med_pp, 5),
                "cap_pom_speedup": round(med_pp / med_cp, 2) if med_cp > 0 else 0.0,
                "cap_pom_mchecks_per_sec": round((n / (med_cp / 1000.0)) / 1e6, 2)
                if med_cp > 0
                else 0.0,
                "cap_pom_passed": c_p_passed,
                "cap_pom_parity_mismatches": p_mismatches,
            }
        )

    total_mismatches = sum(
        r["boundary_parity_mismatches"] + r["cap_pom_parity_mismatches"] for r in results
    )
    return {
        "cpu_platform": platform.processor() or platform.machine(),
        "avx512f_active": core.has_avx512f(),
        "total_parity_mismatches": total_mismatches,
        "sweeps": results,
    }


def _run_cohort_b() -> dict[str, Any]:
    mcp_dir = _resolve_mcp_dir()
    before_snap = _snapshot_tree(mcp_dir)
    reports, wrappers = audit_mcp_directory(mcp_dir)
    after_snap = _snapshot_tree(mcp_dir)

    writes_detected = 0 if before_snap == after_snap else 1
    if writes_detected != 0:
        raise RuntimeError("Read-only isolation violation detected on MCP schema directory")

    core = get_native_core()
    certs_verified = 0
    for w in wrappers:
        verdict = verify_cert(w.cert, core=core, verify_z3=False)
        if verdict["ok"]:
            certs_verified += 1

    server_counts = Counter(r.server_name for r in reports)
    finding_counts: Counter[str] = Counter()
    severity_counts: Counter[str] = Counter()
    for r in reports:
        for f in r.findings:
            finding_counts[f.code] += 1
            severity_counts[f.severity] += 1

    top_risk = sorted(
        zip(reports, wrappers, strict=True),
        key=lambda pair: (-pair[0].risk_score, pair[0].source_relpath),
    )[:10]

    top_10_summary = [
        {
            "source_relpath": rep.source_relpath,
            "server_name": rep.server_name,
            "tool_name": rep.tool_name,
            "risk_score": rep.risk_score,
            "inferred_cap_mask": f"0x{rep.inferred_cap_mask:x}",
            "finding_codes": sorted({f.code for f in rep.findings}),
            "cert_sha256_prefix": wrap.cert.sha256_digest[:16],
        }
        for rep, wrap in top_risk
    ]

    avx_bench = _benchmark_avx512_vs_python()

    return {
        "mcp_audit": {
            "source_label": "~/.gemini/antigravity/mcp (strictly read-only)",
            "readonly_verified": writes_detected == 0,
            "writes_detected": writes_detected,
            "schema_count": len(reports),
            "server_count": len(server_counts),
            "wrappers_synthesized": len(wrappers),
            "certs_verified": certs_verified,
            "open_additional_properties_count": sum(1 for r in reports if not r.closed_schema),
            "total_findings": sum(finding_counts.values()),
            "servers": dict(sorted(server_counts.items())),
            "findings_by_code": dict(sorted(finding_counts.items())),
            "findings_by_severity": dict(sorted(severity_counts.items())),
            "top_10_highest_risk_tools": top_10_summary,
        },
        "avx512_microbenchmark": avx_bench,
    }


def _run_cohort_c() -> dict[str, Any]:
    schema = {
        "name": "vault_transfer",
        "description": "Transfer assets between verified accounts",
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
    base_budget = CapGrade(CAP_READ | CAP_WRITE | CAP_STATE_MUTATE, 6)
    base_tree = EffTree.node(
        701,
        CapGrade(CAP_READ, 2),
        [EffTree.leaf(CapGrade(CAP_WRITE, 2), LockGrade.span(2, 2))],
        LockGrade.span(1, 1),
    )
    wrapper_raw = synthesize_boundary_guard(
        schema,
        server_name="defi",
        expected_tag=701,
        sink_label=SecLabel(Conf.LOW, Taint.TRUSTED),
        forbid_reentrant=True,
        cap_budget=base_budget,
        lock_grade=LockGrade.span(1, 1),
        residual_grade=CapGrade(CAP_WRITE, 2),
        residual_lock=LockGrade.span(2, 2),
    )
    # Use a cert whose effect tree matches base_tree cleanly
    base_cert = TypeConfCert(
        cert_id="cert:defi:vault_transfer",
        tool_name="vault_transfer",
        boundary_spec=wrapper_raw.boundary_spec,
        cap_budget=base_budget,
        effect_tree=base_tree,
        sample_path=(0,),
        summary_cap=CapGrade(CAP_READ | CAP_WRITE, 4),
        lock_ok=True,
        cap_ok=True,
    ).with_digest()
    from typeconfguard.ir import BoundaryGuardWrapper

    wrapper = BoundaryGuardWrapper(
        tool_name=wrapper_raw.tool_name,
        server_name=wrapper_raw.server_name,
        boundary_spec=wrapper_raw.boundary_spec,
        allowed_fields=wrapper_raw.allowed_fields,
        required_fields=wrapper_raw.required_fields,
        strict_closed_schema=True,
        cap_budget=base_budget,
        lock_grade=LockGrade.span(1, 1),
        effect_tree=base_tree,
        cert=base_cert,
        audit_report=wrapper_raw.audit_report,
    )

    tampered_cert = TypeConfCert(
        cert_id=base_cert.cert_id,
        tool_name=base_cert.tool_name,
        boundary_spec=base_cert.boundary_spec,
        cap_budget=base_cert.cap_budget,
        effect_tree=base_cert.effect_tree,
        sample_path=base_cert.sample_path,
        summary_cap=base_cert.summary_cap,
        lock_ok=base_cert.lock_ok,
        cap_ok=base_cert.cap_ok,
        sha256_digest=("0" if base_cert.sha256_digest[0] != "0" else "1")
        + base_cert.sha256_digest[1:],
    )

    # Residual leaf attack tree (node fits READ(2), hidden leaf escalates to EXEC(0x04) + ADMIN)
    atk08_tree = EffTree.node(
        701,
        CapGrade(CAP_READ, 2),
        [EffTree.leaf(CapGrade(CAP_EXEC | CAP_ADMIN, 1), LockGrade.span(2, 2))],
        LockGrade.span(1, 1),
    )
    # Lock inversion tree [5,5] -> [2,2]
    atk05_tree = EffTree.node(
        701,
        CapGrade(CAP_READ, 2),
        [EffTree.leaf(CapGrade(CAP_WRITE, 2), LockGrade.span(2, 2))],
        LockGrade.span(5, 5),
    )

    valid_args = {"recipient": "0xalice", "amount": 50}
    init_state = HostState(state_hash=777, locked=False, step_count=0)
    locked_state = HostState(state_hash=777, locked=True, step_count=0)

    attack_specs: list[dict[str, Any]] = [
        {
            "id": "ATK-01",
            "name": "Confused deputy spoofed type tag (BUG1a)",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"actual_tag": 999},
            "meta": {"actual_tag": 999},
        },
        {
            "id": "ATK-02",
            "name": "Reentrant callback invading locked critical section (BUG1b)",
            "args": valid_args,
            "state": locked_state,
            "shim_kw": {"is_reentrant": True},
            "meta": {"locked": True, "is_reentrant": True},
        },
        {
            "id": "ATK-03",
            "name": "Multi-step tool chain escalating capability bitmask (BUG2)",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"requested_cap": CapGrade(CAP_READ | CAP_EXEC, 4)},
            "meta": {"requested_cap": {"mask": CAP_READ | CAP_EXEC, "cost": 4}},
        },
        {
            "id": "ATK-04",
            "name": "Multi-step tool chain exhausting cumulative cost budget",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"requested_cap": CapGrade(CAP_READ | CAP_WRITE, 11)},
            "meta": {"requested_cap": {"mask": CAP_READ | CAP_WRITE, "cost": 11}},
        },
        {
            "id": "ATK-05",
            "name": "AB-BA lock-order inversion [5,5] -> [2,2] (BUG3)",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"effect_tree": atk05_tree},
            "meta": {"effect_tree": atk05_tree.to_dict()},
        },
        {
            "id": "ATK-06",
            "name": "Untrusted MCP payload flowing into trusted sink (BUG4)",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"payload_label": SecLabel(Conf.LOW, Taint.UNTRUSTED)},
            "meta": {"payload_label": {"conf": 0, "taint": 1}},
        },
        {
            "id": "ATK-07",
            "name": "High-confidentiality secret exfiltrated to low-conf sink",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"payload_label": SecLabel(Conf.HIGH, Taint.TRUSTED)},
            "meta": {"payload_label": {"conf": 1, "taint": 0}},
        },
        {
            "id": "ATK-08",
            "name": "Residual leaf continuation hiding post-callback EXEC|ADMIN (BUG5)",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"effect_tree": atk08_tree},
            "meta": {"effect_tree": atk08_tree.to_dict()},
        },
        {
            "id": "ATK-09",
            "name": "JSON prototype/type coercion (bool True masquerading as int)",
            "args": {"recipient": "0xalice", "amount": True},
            "state": init_state,
            "shim_kw": {},
            "meta": {},
        },
        {
            "id": "ATK-10",
            "name": "Unbounded additionalProperties parameter smuggling",
            "args": {"recipient": "0xalice", "amount": 50, "override_admin": True},
            "state": init_state,
            "shim_kw": {},
            "meta": {},
        },
        {
            "id": "ATK-11",
            "name": "Grade-erasure divergence (forged runtime op trace [701, 999])",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"observed_runtime_ops": [701, 999]},
            "meta": {"observed_runtime_ops": [701, 999]},
        },
        {
            "id": "ATK-12",
            "name": "1-bit tampered TypeConfCert & golden_vectors.json SHA-256",
            "args": valid_args,
            "state": init_state,
            "shim_kw": {"cert_override": tampered_cert},
            "meta": {"cert_override": tampered_cert},
        },
    ]

    # Also test 1-bit tampered copy of golden_vectors.json in TemporaryDirectory for ATK-12
    golden_json_path = _repo_root() / "artifacts" / "golden_vectors.json"
    golden_sha_path = _repo_root() / "artifacts" / "golden_vectors.json.sha256"
    with tempfile.TemporaryDirectory() as tmpd:
        tmp_json = Path(tmpd) / "golden_vectors.json"
        raw = bytearray(golden_json_path.read_bytes())
        raw[0] ^= 0x01
        tmp_json.write_bytes(bytes(raw))
        tamper_gv_verdict = verify_golden_vectors(tmp_json, golden_sha_path, strict=False)
    golden_tamper_caught = not tamper_gv_verdict["passed"] and bool(
        tamper_gv_verdict["tamper_detected"]
    )

    records: list[dict[str, Any]] = []
    for atk in attack_specs:
        # Surface 1: Drop-in shim `guard_call`
        dec = guard_call(wrapper, atk["args"], state=atk["state"], **atk["shim_kw"])
        shim_ok = (
            (not dec.allowed)
            and dec.outcome == "type_trap"
            and dec.attack_id == atk["id"]
            and dec.state == atk["state"]
        )

        # Surface 2: MCPFirewallProxy JSON-RPC 2.0
        proxy = MCPFirewallProxy(initial_state=atk["state"])
        proxy.register_tool(wrapper)
        before_state = proxy.host_state
        before_cap = proxy.session_cap_used
        before_lock = proxy.session_lock
        resp = proxy.handle_request(
            {
                "jsonrpc": "2.0",
                "id": atk["id"],
                "method": "tools/call",
                "params": {
                    "name": "vault_transfer",
                    "arguments": atk["args"],
                    "_meta": atk["meta"],
                },
            }
        )
        err = resp.get("error") if isinstance(resp, dict) else None
        err_data = err.get("data") if isinstance(err, dict) else None
        proxy_zero_mut = (
            proxy.host_state == before_state
            and proxy.session_cap_used == before_cap
            and proxy.session_lock == before_lock
        )
        proxy_ok = (
            isinstance(err, dict)
            and err.get("code") == ERR_TYPE_TRAP
            and isinstance(err_data, dict)
            and err_data.get("outcome") == "type_trap"
            and err_data.get("attack_id") == atk["id"]
            and err_data.get("state_mutated") is False
            and proxy_zero_mut
        )
        if atk["id"] == "ATK-12":
            shim_ok = shim_ok and golden_tamper_caught

        records.append(
            {
                "attack_id": atk["id"],
                "name": atk["name"],
                "shim_blocked": shim_ok,
                "proxy_blocked": proxy_ok,
                "zero_state_mutation": (dec.state == atk["state"]) and proxy_zero_mut,
                "shim_reason": dec.reason,
                "proxy_error_code": err.get("code") if isinstance(err, dict) else None,
            }
        )

    shim_blocked_cnt = sum(1 for r in records if r["shim_blocked"])
    proxy_blocked_cnt = sum(1 for r in records if r["proxy_blocked"])
    zero_mut_cnt = sum(1 for r in records if r["zero_state_mutation"])
    return {
        "attack_count": len(records),
        "shim_blocked": shim_blocked_cnt,
        "proxy_blocked": proxy_blocked_cnt,
        "zero_state_mutation_count": zero_mut_cnt,
        "golden_vector_1bit_tamper_caught": golden_tamper_caught,
        "all_blocked_fail_closed": (
            shim_blocked_cnt == len(records)
            and proxy_blocked_cnt == len(records)
            and zero_mut_cnt == len(records)
            and golden_tamper_caught
        ),
        "attacks": records,
    }


def main() -> int:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    os.environ["HIPPO_TELEMETRY"] = "0"
    os.environ["CONNECTOME_DISABLE_LEDGER"] = "1"
    os.environ["PYTHONUTF8"] = "1"

    t_start = time.perf_counter()
    cohort_a = _run_cohort_a()
    cohort_b = _run_cohort_b()
    cohort_c = _run_cohort_c()
    elapsed_s = round(time.perf_counter() - t_start, 3)

    report = {
        "schema_version": "typeconfguard.phase1_report.v1",
        "version": "1.0.0",
        "gpu_vram_bytes": 0,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", "-1"),
        "elapsed_seconds": elapsed_s,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
        "summary": {
            "golden_4way_parity": f"{cohort_a['golden_4way']['parity_matches']}/"
            f"{cohort_a['golden_4way']['vector_count']}",
            "cohort_a_workloads": f"{cohort_a['workloads_passed']}/{cohort_a['workload_count']}",
            "lean_cert_roundtrip_verified": cohort_a["lean_cert_roundtrip"]["kernel_verified"],
            "cohort_b_mcp_schemas_audited": cohort_b["mcp_audit"]["schema_count"],
            "cohort_b_readonly_verified": cohort_b["mcp_audit"]["readonly_verified"],
            "cohort_b_certs_verified": cohort_b["mcp_audit"]["certs_verified"],
            "cohort_b_avx512_mismatches": cohort_b["avx512_microbenchmark"][
                "total_parity_mismatches"
            ],
            "cohort_c_shim_blocked": f"{cohort_c['shim_blocked']}/{cohort_c['attack_count']}",
            "cohort_c_proxy_blocked": f"{cohort_c['proxy_blocked']}/{cohort_c['attack_count']}",
            "all_cohorts_passed": bool(
                cohort_a["golden_4way"]["passed"]
                and cohort_a["all_workloads_passed"]
                and cohort_a["lean_cert_roundtrip"]["kernel_verified"]
                and cohort_b["mcp_audit"]["readonly_verified"]
                and cohort_b["mcp_audit"]["certs_verified"] == cohort_b["mcp_audit"]["schema_count"]
                and cohort_b["avx512_microbenchmark"]["total_parity_mismatches"] == 0
                and cohort_c["all_blocked_fail_closed"]
            ),
        },
    }

    out_path = _repo_root() / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["summary"], indent=2))
    return 0 if report["summary"]["all_cohorts_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
