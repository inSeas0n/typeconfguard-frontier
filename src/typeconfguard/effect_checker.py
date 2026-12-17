"""Typed POM (CapGrade, LockGrade) & flexibly graded EffTree verifier + Z3 mirror.

Implements exact Pure-Python reference semantics and a Z3 SMT mirror for 4-way
semantic-fidelity verification against Lean 4.37.0 and C++20/AVX-512F.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import z3

from typeconfguard.ir import (
    BoundarySpec,
    CapGrade,
    EffTree,
    LockGrade,
    RuntimePayload,
    SecLabel,
    UngradedTree,
)


def check_ifc_flow(src: SecLabel, dst: SecLabel) -> bool:
    """TC1: Check src <= dst on the (Conf x Taint) security lattice."""
    return src.flow_le(dst)


def check_boundary(spec: BoundarySpec, locked: bool, payload: RuntimePayload) -> bool:
    """TC2: Runtime boundary guard enforcing tag equality, IFC flow, and non-reentrancy."""
    if payload.actual_tag != spec.expected_tag:
        return False
    if not check_ifc_flow(payload.payload_label, spec.sink_label):
        return False
    if spec.forbid_reentrant and locked and payload.is_reentrant:
        return False
    return True


def tree_cap_summary(tree: EffTree) -> CapGrade:
    """Bottom-up exact capability-mask union and worst-case cost across all traces."""
    if tree.kind == "leaf":
        return tree.cap
    child_acc = CapGrade.one()
    for child in tree.children:
        child_acc = child_acc.join(tree_cap_summary(child))
    return tree.cap.mul(child_acc)


def check_lock_tree(tree: EffTree, prefix_lock: LockGrade | None = None) -> bool:
    """Top-down strict ascending LockGrade check across every trace and residual leaf."""
    cur = prefix_lock if prefix_lock is not None else LockGrade.empty()
    next_lock = cur.seq(tree.lock)
    if next_lock is None:
        return False
    if tree.kind == "leaf":
        return True
    return all(check_lock_tree(child, next_lock) for child in tree.children)


def erase_grades(tree: EffTree) -> UngradedTree:
    """TC4b: Erase all static CapGrade and LockGrade annotations from an EffTree."""
    if tree.kind == "leaf":
        return UngradedTree.leaf()
    return UngradedTree.node(tree.op_id, tuple(erase_grades(c) for c in tree.children))


@dataclass(frozen=True)
class EffectTreeCheckResult:
    """Structured result of certifying a flexibly graded effect tree."""

    summary: CapGrade
    cap_ok: bool
    lock_ok: bool
    overall_ok: bool


def certify_effect_tree_ref(cap_budget: CapGrade, tree: EffTree) -> EffectTreeCheckResult:
    """Certify an EffTree against cap_budget (TC4a) and strict ascending lock order (TC3b)."""
    summary = tree_cap_summary(tree)
    cap_ok = summary.le(cap_budget)
    lock_ok = check_lock_tree(tree)
    return EffectTreeCheckResult(
        summary=summary,
        cap_ok=cap_ok,
        lock_ok=lock_ok,
        overall_ok=cap_ok and lock_ok,
    )


def _z3_eval_bool(expr: Any) -> bool:
    """Evaluate a ground Z3 boolean formula fail-closed (unknown raises)."""
    s = z3.Solver()
    s.add(expr)
    res = s.check()
    if res == z3.sat:
        return True
    if res == z3.unsat:
        return False
    raise RuntimeError(f"Z3 returned {res} (fail-closed)")


def z3_check_ifc_flow(src: SecLabel, dst: SecLabel) -> bool:
    """Z3 symbolic evaluation of IFC flow order."""
    sc, st = z3.IntVal(int(src.conf)), z3.IntVal(int(src.taint))
    dc, dt = z3.IntVal(int(dst.conf)), z3.IntVal(int(dst.taint))
    return _z3_eval_bool(z3.And(sc <= dc, st <= dt))


def z3_check_boundary(spec: BoundarySpec, locked: bool, payload: RuntimePayload) -> bool:
    """Z3 symbolic evaluation of BoundaryCheck."""
    tag_ok = z3.IntVal(payload.actual_tag) == z3.IntVal(spec.expected_tag)
    flow_ok = z3.And(
        z3.IntVal(int(payload.payload_label.conf)) <= z3.IntVal(int(spec.sink_label.conf)),
        z3.IntVal(int(payload.payload_label.taint)) <= z3.IntVal(int(spec.sink_label.taint)),
    )
    re_ok = z3.Not(
        z3.And(
            z3.BoolVal(spec.forbid_reentrant),
            z3.BoolVal(locked),
            z3.BoolVal(payload.is_reentrant),
        )
    )
    return _z3_eval_bool(z3.And(tag_ok, flow_ok, re_ok))


def z3_check_cap_le(grade: CapGrade, budget: CapGrade) -> bool:
    """Z3 BitVec(64) + Int evaluation of CapGrade.le."""
    gm = z3.BitVecVal(grade.mask, 64)
    bm = z3.BitVecVal(budget.mask, 64)
    gc = z3.IntVal(grade.cost)
    bc = z3.IntVal(budget.cost)
    return _z3_eval_bool(z3.And((gm & ~bm) == z3.BitVecVal(0, 64), gc <= bc))


def _z3_lock_tree_ok(tree: EffTree, prefix: LockGrade) -> bool:
    """Z3 evaluation of strict ascending LockGrade constraints down every branch."""
    step = tree.lock
    if step.kind == "span":
        if not _z3_eval_bool(z3.IntVal(step.lo) <= z3.IntVal(step.hi)):
            return False
    if prefix.kind == "empty":
        next_lock = step
    elif step.kind == "empty":
        next_lock = prefix
    else:
        if not _z3_eval_bool(z3.IntVal(prefix.hi) < z3.IntVal(step.lo)):
            return False
        next_lock = LockGrade.span(prefix.lo, step.hi)

    if tree.kind == "leaf":
        return True
    return all(_z3_lock_tree_ok(child, next_lock) for child in tree.children)


def z3_verify_vector(
    spec: BoundarySpec,
    locked: bool,
    payload: RuntimePayload,
    cap_budget: CapGrade,
    tree: EffTree,
) -> dict[str, Any]:
    """Run the Z3 symbolic reference oracle on a complete golden vector."""
    ifc_ok = z3_check_ifc_flow(payload.payload_label, spec.sink_label)
    boundary_ok = z3_check_boundary(spec, locked, payload)
    summary = tree_cap_summary(tree)
    cap_ok = z3_check_cap_le(summary, cap_budget)
    lock_ok = _z3_lock_tree_ok(tree, LockGrade.empty())
    return {
        "ifc_flow_ok": ifc_ok,
        "boundary_ok": boundary_ok,
        "cap_ok": cap_ok,
        "lock_ok": lock_ok,
        "tree_cap_mask": summary.mask,
        "tree_cap_cost": summary.cost,
    }
