"""Live Small-Step Real-vs-Ideal Attacker VM & Ungraded Erasure Operational Oracle.

Directly executes:
- TC2: Real guarded small-step machine against unrestricted ill-typed attacker payloads
  side-by-side with the Ideal well-typed machine driven by the constructive emulator,
  asserting bit-exact state/output parity and zero mutation on every TypeTrap.
- TC4a/TC4b: Graded small-step execution on `EffTree` side-by-side with live ungraded
  execution on `eraseGrades(tree)`, verifying exact trace commutation and residual-leaf
  capability/cost & lock-order adherence.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Literal

from typeconfguard.effect_checker import check_boundary, erase_grades
from typeconfguard.ir import (
    BoundarySpec,
    CapGrade,
    EffTree,
    HostState,
    LockGrade,
    RuntimePayload,
    UngradedTree,
)

HostTransition = Callable[[HostState, RuntimePayload], tuple[HostState, int]]


def default_host_fn(st: HostState, payload: RuntimePayload) -> tuple[HostState, int]:
    """Deterministic host transition matching Lean `sampleHostFn`."""
    next_st = HostState(
        state_hash=st.state_hash + payload.payload_value,
        locked=st.locked,
        step_count=st.step_count + 1,
    )
    return next_st, payload.payload_value + 1


@dataclass(frozen=True)
class StepOutcome:
    """Small-step outcome of a real or ideal execution step."""

    kind: Literal["type_trap", "accepted"]
    state: HostState
    out_val: int = 0


@dataclass(frozen=True)
class IdealAction:
    """Ideal well-typed attacker action: either abort_trap or submit(admissible payload)."""

    kind: Literal["abort_trap", "submit"]
    payload: RuntimePayload | None = None


def real_guarded_step(
    spec: BoundarySpec,
    host_fn: HostTransition,
    state: HostState,
    payload: RuntimePayload,
) -> StepOutcome:
    """Real small-step execution guarded by runtime BoundaryCheck."""
    if check_boundary(spec, state.locked, payload):
        next_st, out_val = host_fn(state, payload)
        return StepOutcome("accepted", next_st, out_val)
    return StepOutcome("type_trap", state, 0)


def emulate_real_attacker(
    spec: BoundarySpec,
    state: HostState,
    payload: RuntimePayload,
) -> IdealAction:
    """Constructive simulator mapping any real attacker payload to an IdealAction."""
    if check_boundary(spec, state.locked, payload):
        return IdealAction("submit", payload)
    return IdealAction("abort_trap", None)


def ideal_step(
    host_fn: HostTransition,
    state: HostState,
    action: IdealAction,
) -> StepOutcome:
    """Ideal small-step execution facing only well-typed IdealActions."""
    if action.kind == "abort_trap" or action.payload is None:
        return StepOutcome("type_trap", state, 0)
    next_st, out_val = host_fn(state, action.payload)
    return StepOutcome("accepted", next_st, out_val)


@dataclass(frozen=True)
class RealIdealTraceResult:
    """Live differential execution trace comparing real vs. ideal small-step VMs."""

    final_real_state: HostState
    final_ideal_state: HostState
    real_outcomes: tuple[StepOutcome, ...]
    ideal_outcomes: tuple[StepOutcome, ...]
    emulation_exact: bool
    zero_trap_mutation: bool


def run_real_vs_ideal_trace(
    spec: BoundarySpec,
    payloads: list[RuntimePayload],
    initial_state: HostState | None = None,
    host_fn: HostTransition = default_host_fn,
) -> RealIdealTraceResult:
    """Execute a multi-step attacker sequence on BOTH real and ideal small-step VMs."""
    r_st = initial_state if initial_state is not None else HostState()
    i_st = r_st
    r_outs: list[StepOutcome] = []
    i_outs: list[StepOutcome] = []
    zero_mut = True

    for payload in payloads:
        prev_r = r_st
        r_out = real_guarded_step(spec, host_fn, r_st, payload)
        i_act = emulate_real_attacker(spec, i_st, payload)
        i_out = ideal_step(host_fn, i_st, i_act)

        if r_out.kind == "type_trap" and r_out.state != prev_r:
            zero_mut = False

        r_st = r_out.state
        i_st = i_out.state
        r_outs.append(r_out)
        i_outs.append(i_out)

    emulation_exact = r_st == i_st and r_outs == i_outs
    return RealIdealTraceResult(
        final_real_state=r_st,
        final_ideal_state=i_st,
        real_outcomes=tuple(r_outs),
        ideal_outcomes=tuple(i_outs),
        emulation_exact=emulation_exact,
        zero_trap_mutation=zero_mut,
    )


def run_graded_trace(
    tree: EffTree,
    path: list[int] | tuple[int, ...],
) -> tuple[list[int], CapGrade, LockGrade] | None:
    """Execute a complete root-to-leaf trace on a graded EffTree."""
    cur_tree = tree
    acc_cap = CapGrade.one()
    acc_lock = LockGrade.empty()
    ops: list[int] = []

    for idx in path:
        if cur_tree.kind != "node":
            return None
        next_lock = acc_lock.seq(cur_tree.lock)
        if next_lock is None:
            return None
        if idx < 0 or idx >= len(cur_tree.children):
            return None
        ops.append(cur_tree.op_id)
        acc_cap = acc_cap.mul(cur_tree.cap)
        acc_lock = next_lock
        cur_tree = cur_tree.children[idx]

    if cur_tree.kind != "leaf":
        return None
    final_lock = acc_lock.seq(cur_tree.lock)
    if final_lock is None:
        return None
    total_cap = acc_cap.mul(cur_tree.cap)
    return ops, total_cap, final_lock


def run_ungraded_trace(
    erased: UngradedTree,
    path: list[int] | tuple[int, ...],
) -> list[int] | None:
    """Execute a complete root-to-leaf trace on an ungraded erased runtime tree."""
    cur = erased
    ops: list[int] = []
    for idx in path:
        if cur.kind != "node":
            return None
        if idx < 0 or idx >= len(cur.children):
            return None
        ops.append(cur.op_id)
        cur = cur.children[idx]
    if cur.kind != "leaf":
        return None
    return ops


@dataclass(frozen=True)
class ErasureOracleResult:
    """Result of live graded vs. ungraded runtime erasure execution."""

    graded_ops: list[int] | None
    erased_ops: list[int] | None
    erasure_match: bool
    trace_cap: CapGrade | None
    trace_cap_ok: bool
    trace_lock_ok: bool


def verify_erasure_oracle(
    tree: EffTree,
    cap_budget: CapGrade,
    path: list[int] | tuple[int, ...],
    observed_runtime_ops: list[int] | None = None,
) -> ErasureOracleResult:
    """Run live graded trace vs. ungraded erased runtime oracle (TC4b).

    If `observed_runtime_ops` is supplied (e.g., from an untrusted runtime trace),
    rejects fail-closed whenever it diverges from the erased tree trace (ATK-11).
    """
    graded = run_graded_trace(tree, path)
    erased_tree = erase_grades(tree)
    erased_ops = run_ungraded_trace(erased_tree, path)

    graded_ops = graded[0] if graded is not None else None
    erasure_match = graded_ops == erased_ops
    if observed_runtime_ops is not None and observed_runtime_ops != erased_ops:
        erasure_match = False

    trace_cap = graded[1] if graded is not None else None
    trace_cap_ok = trace_cap is not None and trace_cap.le(cap_budget)
    trace_lock_ok = graded is not None and graded[2].wf()
    return ErasureOracleResult(
        graded_ops=graded_ops,
        erased_ops=erased_ops,
        erasure_match=erasure_match,
        trace_cap=trace_cap,
        trace_cap_ok=trace_cap_ok,
        trace_lock_ok=trace_lock_ok,
    )
