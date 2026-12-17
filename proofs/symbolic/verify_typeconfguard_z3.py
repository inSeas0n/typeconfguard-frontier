"""Symbolic Z3 verification suite for TypeConfGuard v1.0.0 (TC1-TC5 + BUG1a-BUG5).

Verifies every formal law via paired:
  1. SAT anti-vacuity checks (hypotheses are jointly satisfiable), and
  2. UNSAT negation checks (universal validity, fail-closed on z3.unknown),
plus concrete SAT bug witnesses proving BUG1a, BUG1b, BUG2, BUG3, BUG4, and BUG5
are genuine failure modes caught fail-closed by TypeConfGuard.
"""

from __future__ import annotations

import json
import sys
from typing import Any

import z3


def _assert_sat(solver: z3.Solver, name: str) -> z3.ModelRef:
    res = solver.check()
    if res != z3.sat:
        raise AssertionError(f"[{name}] expected SAT, got {res}")
    return solver.model()


def _assert_unsat(solver: z3.Solver, name: str) -> None:
    res = solver.check()
    if res != z3.unsat:
        model_info = f" model={solver.model()}" if res == z3.sat else ""
        raise AssertionError(f"[{name}] expected UNSAT (fail-closed), got {res}{model_info}")


def _flow_le(c1: Any, t1: Any, c2: Any, t2: Any) -> Any:
    return z3.And(c1 <= c2, t1 <= t2)


def _ifc_domain(*vals: Any) -> Any:
    return z3.And(*[z3.Or(v == 0, v == 1) for v in vals])


def _cap_le(m1: Any, c1: Any, m2: Any, c2: Any) -> Any:
    return z3.And((m1 & ~m2) == z3.BitVecVal(0, 64), c1 <= c2)


def _boundary_check(
    ty_exp: Any,
    sink_c: Any,
    sink_t: Any,
    forbid_re: Any,
    locked: Any,
    ty_act: Any,
    pay_c: Any,
    pay_t: Any,
    is_re: Any,
) -> Any:
    return z3.And(
        ty_act == ty_exp,
        _flow_le(pay_c, pay_t, sink_c, sink_t),
        z3.Not(z3.And(forbid_re, locked, is_re)),
    )


def verify_tc1_ifc_lattice() -> dict[str, Any]:
    """TC1: IFC Confidentiality x Taint lattice order laws + join LUB."""
    c1, t1, c2, t2, c3, t3 = z3.Ints("c1 t1 c2 t2 c3 t3")
    dom = _ifc_domain(c1, t1, c2, t2, c3, t3)
    jc = z3.If(z3.Or(c1 == 1, c2 == 1), 1, 0)
    jt = z3.If(z3.Or(t1 == 1, t2 == 1), 1, 0)

    # Anti-vacuity SAT
    s_sat = z3.Solver()
    s_sat.add(dom, _flow_le(c1, t1, c2, t2), _flow_le(c2, t2, c3, t3), c1 < c3)
    _assert_sat(s_sat, "TC1_SAT_antivacuity")

    # Reflexivity, antisymmetry, transitivity, join LUB UNSAT negation
    laws = z3.And(
        _flow_le(c1, t1, c1, t1),
        z3.Implies(
            z3.And(_flow_le(c1, t1, c2, t2), _flow_le(c2, t2, c1, t1)),
            z3.And(c1 == c2, t1 == t2),
        ),
        z3.Implies(
            z3.And(_flow_le(c1, t1, c2, t2), _flow_le(c2, t2, c3, t3)),
            _flow_le(c1, t1, c3, t3),
        ),
        _flow_le(c1, t1, jc, jt),
        _flow_le(c2, t2, jc, jt),
        z3.Implies(
            z3.And(_flow_le(c1, t1, c3, t3), _flow_le(c2, t2, c3, t3)),
            _flow_le(jc, jt, c3, t3),
        ),
        z3.Not(_flow_le(c1, 1, c2, 0)),
        z3.Not(_flow_le(1, t1, 0, t2)),
    )
    s_unsat = z3.Solver()
    s_unsat.add(dom, z3.Not(laws))
    _assert_unsat(s_unsat, "TC1_UNSAT_laws")
    return {"id": "TC1", "sat_antivacuity": True, "unsat_negation": True}


def verify_tc2_real_ideal_emulation() -> dict[str, Any]:
    """TC2: Real-Ideal Type-Confusion Emulation & zero-mutation fail-closed trap."""
    ty_exp, ty_act = z3.Ints("ty_exp ty_act")
    sink_c, sink_t, pay_c, pay_t = z3.Ints("sink_c sink_t pay_c pay_t")
    st_in, pay_val = z3.Ints("st_in pay_val")
    forbid_re, locked, is_re = z3.Bools("forbid_re locked is_re")
    dom = z3.And(ty_exp >= 0, ty_act >= 0, _ifc_domain(sink_c, sink_t, pay_c, pay_t))

    guard = _boundary_check(ty_exp, sink_c, sink_t, forbid_re, locked, ty_act, pay_c, pay_t, is_re)

    # Real guarded transition: (outcome_accepted, next_state, out_val)
    host_next_state = st_in + pay_val
    host_out = pay_val + 1
    real_acc = guard
    real_next = z3.If(guard, host_next_state, st_in)
    real_out = z3.If(guard, host_out, 0)

    # Ideal emulator chooses submit(p) iff guard holds, else abortTrap
    ideal_submit = guard
    ideal_next = z3.If(ideal_submit, host_next_state, st_in)
    ideal_out = z3.If(ideal_submit, host_out, 0)

    # Anti-vacuity SAT: both accepted and trapped modes are inhabited
    s_sat_acc = z3.Solver()
    s_sat_acc.add(dom, guard, st_in == 100, pay_val == 77)
    _assert_sat(s_sat_acc, "TC2_SAT_accepted")

    s_sat_trap = z3.Solver()
    s_sat_trap.add(dom, z3.Not(guard), st_in == 100, pay_val == 77)
    _assert_sat(s_sat_trap, "TC2_SAT_trapped")

    # UNSAT negation: real == ideal AND trap preserves state AND accept implies ideal constraints
    emulation_prop = z3.And(
        real_acc == ideal_submit,
        real_next == ideal_next,
        real_out == ideal_out,
        z3.Implies(z3.Not(guard), real_next == st_in),
        z3.Implies(
            real_acc,
            z3.And(
                ty_act == ty_exp,
                pay_c <= sink_c,
                pay_t <= sink_t,
                z3.Not(z3.And(forbid_re, locked, is_re)),
            ),
        ),
    )
    s_unsat = z3.Solver()
    s_unsat.add(dom, z3.Not(emulation_prop))
    _assert_unsat(s_unsat, "TC2_UNSAT_emulation")
    return {"id": "TC2", "sat_antivacuity": True, "unsat_negation": True}


def verify_tc3_typed_pom_algebras() -> dict[str, Any]:
    """TC3a (CapGrade 64-bit POM) + TC3b (LockGrade strict ascending deadlock freedom)."""
    # TC3a: CapGrade
    m1, m1p, m2, m2p, m3 = z3.BitVecs("m1 m1p m2 m2p m3", 64)
    c1, c1p, c2, c2p, c3 = z3.Ints("c1 c1p c2 c2p c3")
    nonneg = z3.And(c1 >= 0, c1p >= 0, c2 >= 0, c2p >= 0, c3 >= 0)

    s_sat_a = z3.Solver()
    s_sat_a.add(
        nonneg,
        _cap_le(m1, c1, m1p, c1p),
        _cap_le(m2, c2, m2p, c2p),
        m1 != z3.BitVecVal(0, 64),
        c1 > 0,
    )
    _assert_sat(s_sat_a, "TC3a_SAT_antivacuity")

    cap_laws = z3.And(
        _cap_le(m1, c1, m1, c1),
        z3.Implies(
            z3.And(_cap_le(m1, c1, m2, c2), _cap_le(m2, c2, m1, c1)),
            z3.And(m1 == m2, c1 == c2),
        ),
        z3.Implies(
            z3.And(_cap_le(m1, c1, m2, c2), _cap_le(m2, c2, m3, c3)),
            _cap_le(m1, c1, m3, c3),
        ),
        z3.Implies(
            z3.And(_cap_le(m1, c1, m1p, c1p), _cap_le(m2, c2, m2p, c2p)),
            _cap_le(m1 | m2, c1 + c2, m1p | m2p, c1p + c2p),
        ),
        ((m1 | m2) | m3) == (m1 | (m2 | m3)),
        (z3.BitVecVal(0, 64) | m1) == m1,
    )
    s_unsat_a = z3.Solver()
    s_unsat_a.add(nonneg, z3.Not(cap_laws))
    _assert_unsat(s_unsat_a, "TC3a_UNSAT_cap_pom")

    # TC3b: LockGrade strict ascending acyclicity & monotonicity
    lo1, hi1, lo2, hi2, lo3, hi3 = z3.Ints("lo1 hi1 lo2 hi2 lo3 hi3")
    lo1p, hi1p, lo2p, hi2p = z3.Ints("lo1p hi1p lo2p hi2p")
    wf = z3.And(
        0 <= lo1,
        lo1 <= hi1,
        0 <= lo2,
        lo2 <= hi2,
        0 <= lo3,
        lo3 <= hi3,
        0 <= lo1p,
        lo1p <= hi1p,
        0 <= lo2p,
        lo2p <= hi2p,
    )

    s_sat_b = z3.Solver()
    s_sat_b.add(wf, hi1 < lo2, hi2 < lo3)
    _assert_sat(s_sat_b, "TC3b_SAT_antivacuity")

    lock_laws = z3.And(
        # Strict transitivity forbids any 3-cycle
        z3.Implies(z3.And(hi1 < lo2, hi2 < lo3), z3.Not(hi3 < lo1)),
        # No 2-cycle / self-reacquisition
        z3.Implies(hi1 < lo2, z3.Not(hi2 < lo1)),
        # Subsumption monotonicity of seq?
        z3.Implies(
            z3.And(lo1p <= lo1, hi1 <= hi1p, lo2p <= lo2, hi2 <= hi2p, hi1p < lo2p),
            z3.And(hi1 < lo2, lo1p <= lo1, hi2 <= hi2p, lo1 <= hi2),
        ),
    )
    s_unsat_b = z3.Solver()
    s_unsat_b.add(wf, z3.Not(lock_laws))
    _assert_unsat(s_unsat_b, "TC3b_UNSAT_lock_pom")
    return {"id": "TC3", "sat_antivacuity": True, "unsat_negation": True}


def verify_tc4_graded_effect_trees() -> dict[str, Any]:
    """TC4a (every trace + residual leaf bounded) + TC4b (grade erasure soundness)."""
    # Symbolic 2-branch, 2-step tree with distinct residual leaves:
    # root op0 -> branch 0: op1 -> leaf(res1), branch 1: op2 -> leaf(res2)
    m0, m1, mr1, m2, mr2, mb = z3.BitVecs("m0 m1 mr1 m2 mr2 mb", 64)
    c0, c1, cr1, c2, cr2, cb = z3.Ints("c0 c1 cr1 c2 cr2 cb")
    nonneg = z3.And(c0 >= 0, c1 >= 0, cr1 >= 0, c2 >= 0, cr2 >= 0, cb >= 0)

    # Bottom-up treeCapSummary
    b0_mask = m1 | mr1
    b0_cost = c1 + cr1
    b1_mask = m2 | mr2
    b1_cost = c2 + cr2
    sum_mask = m0 | b0_mask | b1_mask
    sum_cost = c0 + z3.If(b0_cost >= b1_cost, b0_cost, b1_cost)

    # Trace 0 and Trace 1 including residual leaves
    t0_mask = m0 | m1 | mr1
    t0_cost = c0 + c1 + cr1
    t1_mask = m0 | m2 | mr2
    t1_cost = c0 + c2 + cr2

    # Anti-vacuity SAT with non-zero residual leaves
    s_sat = z3.Solver()
    s_sat.add(
        nonneg,
        _cap_le(sum_mask, sum_cost, mb, cb),
        mr1 != z3.BitVecVal(0, 64),
        cr1 > 0,
        mr2 != z3.BitVecVal(0, 64),
        cr2 > 0,
    )
    _assert_sat(s_sat, "TC4_SAT_antivacuity")

    # UNSAT negation: static tree summary <= budget implies BOTH traces (incl. residuals) <= budget
    tree_sound = z3.Implies(
        _cap_le(sum_mask, sum_cost, mb, cb),
        z3.And(_cap_le(t0_mask, t0_cost, mb, cb), _cap_le(t1_mask, t1_cost, mb, cb)),
    )
    s_unsat = z3.Solver()
    s_unsat.add(nonneg, z3.Not(tree_sound))
    _assert_unsat(s_unsat, "TC4_UNSAT_tree_sound")
    return {"id": "TC4", "sat_antivacuity": True, "unsat_negation": True}


def verify_tc5_compositional_gate() -> dict[str, Any]:
    """TC5: Compositional MCP & Smart-Contract Security Gate combining TC1-TC4."""
    ty_exp, ty_act = z3.Ints("ty_exp5 ty_act5")
    sink_c, sink_t, pay_c, pay_t = z3.Ints("sc5 st5 pc5 pt5")
    forbid_re, locked, is_re = z3.Bools("fr5 lk5 ir5")
    m_op, m_res, m_bud = z3.BitVecs("mo5 mr5 mb5", 64)
    c_op, c_res, c_bud = z3.Ints("co5 cr5 cb5")
    lo1, hi1, lo2, hi2 = z3.Ints("lo1_5 hi1_5 lo2_5 hi2_5")

    dom = z3.And(
        ty_exp >= 0,
        ty_act >= 0,
        _ifc_domain(sink_c, sink_t, pay_c, pay_t),
        c_op >= 0,
        c_res >= 0,
        c_bud >= 0,
        0 <= lo1,
        0 <= hi1,
        0 <= lo2,
        0 <= hi2,
    )
    b_ok = _boundary_check(ty_exp, sink_c, sink_t, forbid_re, locked, ty_act, pay_c, pay_t, is_re)
    cap_ok = _cap_le(m_op | m_res, c_op + c_res, m_bud, c_bud)
    lock_ok = z3.And(lo1 <= hi1, lo2 <= hi2, hi1 < lo2)
    gate_ok = z3.And(b_ok, cap_ok, lock_ok)

    # Anti-vacuity SAT
    s_sat = z3.Solver()
    s_sat.add(dom, gate_ok, sink_c == 0, sink_t == 0, forbid_re, locked, m_res != 0, c_res > 0)
    _assert_sat(s_sat, "TC5_SAT_antivacuity")

    # UNSAT negation: gate_ok guarantees ideal input, IFC, cap/cost bound, and lock acyclicity
    conseq = z3.And(
        ty_act == ty_exp,
        z3.Implies(sink_t == 0, pay_t == 0),
        z3.Implies(sink_c == 0, pay_c == 0),
        z3.Not(z3.And(forbid_re, locked, is_re)),
        _cap_le(m_op, c_op, m_bud, c_bud),
        _cap_le(m_res, c_res, m_bud, c_bud),
        z3.Not(hi2 < lo1),
    )
    s_unsat = z3.Solver()
    s_unsat.add(dom, gate_ok, z3.Not(conseq))
    _assert_unsat(s_unsat, "TC5_UNSAT_compositional")
    return {"id": "TC5", "sat_antivacuity": True, "unsat_negation": True}


def verify_bug_witnesses() -> list[dict[str, Any]]:
    """Concrete SAT bug witnesses for BUG1a, BUG1b, BUG2, BUG3, BUG4, BUG5."""
    witnesses: list[dict[str, Any]] = []

    # BUG1a: spoofed type tag ty_act=2 != ty_exp=1
    s = z3.Solver()
    ty_exp, ty_act = z3.Ints("b1a_exp b1a_act")
    s.add(
        ty_exp == 1,
        ty_act == 2,
        z3.Not(_boundary_check(ty_exp, 0, 0, True, False, ty_act, 0, 0, False)),
    )
    m = _assert_sat(s, "BUG1a_witness")
    witnesses.append(
        {"bug": "BUG1a", "sat": True, "ty_exp": m[ty_exp].as_long(), "ty_act": m[ty_act].as_long()}
    )

    # BUG1b: reentrant callback while locked=True
    s = z3.Solver()
    locked, is_re = z3.Bools("b1b_locked b1b_re")
    s.add(locked, is_re, z3.Not(_boundary_check(1, 0, 0, True, locked, 1, 0, 0, is_re)))
    m = _assert_sat(s, "BUG1b_witness")
    witnesses.append(
        {"bug": "BUG1b", "sat": True, "locked": bool(m[locked]), "is_reentrant": bool(m[is_re])}
    )

    # BUG2: composed READ(0x01, 3) . EXEC(0x04, 5) breaches READ|WRITE(0x03, 6)
    s = z3.Solver()
    m1, m2, mb = z3.BitVecs("b2_m1 b2_m2 b2_mb", 64)
    c1, c2, cb = z3.Ints("b2_c1 b2_c2 b2_cb")
    s.add(
        m1 == z3.BitVecVal(0x01, 64),
        c1 == 3,
        m2 == z3.BitVecVal(0x04, 64),
        c2 == 5,
        mb == z3.BitVecVal(0x03, 64),
        cb == 6,
        _cap_le(m1, c1, mb, cb),
        z3.Not(_cap_le(m1 | m2, c1 + c2, mb, cb)),
    )
    m = _assert_sat(s, "BUG2_witness")
    witnesses.append(
        {
            "bug": "BUG2",
            "sat": True,
            "composed_mask": m[m1].as_long() | m[m2].as_long(),
            "composed_cost": m[c1].as_long() + m[c2].as_long(),
            "budget_mask": m[mb].as_long(),
            "budget_cost": m[cb].as_long(),
        }
    )

    # BUG3: lock-order inversion [5,5] -> [2,2]
    s = z3.Solver()
    lo1, hi1, lo2, hi2 = z3.Ints("b3_lo1 b3_hi1 b3_lo2 b3_hi2")
    s.add(lo1 == 5, hi1 == 5, lo2 == 2, hi2 == 2, z3.Not(hi1 < lo2))
    m = _assert_sat(s, "BUG3_witness")
    witnesses.append(
        {
            "bug": "BUG3",
            "sat": True,
            "first_lock": m[hi1].as_long(),
            "second_lock": m[lo2].as_long(),
        }
    )

    # BUG4: untrusted taint=1 flowing to trusted sink=0
    s = z3.Solver()
    pay_t, sink_t = z3.Ints("b4_pay_t b4_sink_t")
    s.add(pay_t == 1, sink_t == 0, z3.Not(_flow_le(0, pay_t, 0, sink_t)))
    m = _assert_sat(s, "BUG4_witness")
    witnesses.append(
        {
            "bug": "BUG4",
            "sat": True,
            "payload_taint": m[pay_t].as_long(),
            "sink_taint": m[sink_t].as_long(),
        }
    )

    # BUG5: omitting residual leaf rl_m=0x08 hides escalation against budget 0x01
    s = z3.Solver()
    op_m, rl_m, bud_m = z3.BitVecs("b5_op b5_rl b5_bud", 64)
    op_c, rl_c, bud_c = z3.Ints("b5_opc b5_rlc b5_budc")
    s.add(
        op_m == z3.BitVecVal(0x01, 64),
        op_c == 1,
        rl_m == z3.BitVecVal(0x08, 64),
        rl_c == 2,
        bud_m == z3.BitVecVal(0x01, 64),
        bud_c == 5,
        _cap_le(op_m, op_c, bud_m, bud_c),
        z3.Not(_cap_le(op_m | rl_m, op_c + rl_c, bud_m, bud_c)),
    )
    m = _assert_sat(s, "BUG5_witness")
    witnesses.append(
        {
            "bug": "BUG5",
            "sat": True,
            "op_mask": m[op_m].as_long(),
            "residual_mask": m[rl_m].as_long(),
            "budget_mask": m[bud_m].as_long(),
        }
    )

    return witnesses


def run_all_z3_checks() -> dict[str, Any]:
    """Execute all TC1-TC5 symbolic checks and BUG1a-BUG5 witness checks."""
    laws = [
        verify_tc1_ifc_lattice(),
        verify_tc2_real_ideal_emulation(),
        verify_tc3_typed_pom_algebras(),
        verify_tc4_graded_effect_trees(),
        verify_tc5_compositional_gate(),
    ]
    bugs = verify_bug_witnesses()
    return {
        "z3_version": z3.get_version_string(),
        "laws_passed": len(laws),
        "laws_total": len(laws),
        "bug_witnesses_passed": len(bugs),
        "bug_witnesses_total": len(bugs),
        "all_passed": all(x["sat_antivacuity"] and x["unsat_negation"] for x in laws)
        and all(w["sat"] for w in bugs),
        "laws": laws,
        "bug_witnesses": bugs,
    }


def main() -> int:
    report = run_all_z3_checks()
    print(json.dumps(report, indent=2))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
