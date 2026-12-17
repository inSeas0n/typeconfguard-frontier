"""Drop-in Developer Shim for TypeConfGuard v1.0.0.

Provides ergonomic fail-closed entrypoints:
  - `audit_mcp_schema` / `audit_mcp_directory`
  - `synthesize_boundary_guard`
  - `certify_effect_tree`
  - `verify_cert`
  - `guard_call` (enforces closed schema, zero coercion, real-ideal BoundaryCheck,
    CapGrade POM, LockGrade deadlock-freedom, residual leaf verification,
    grade-erasure commutation, and SHA-256 certificate integrity).
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal

from typeconfguard.attacker_vm import (
    emulate_real_attacker,
    ideal_step,
    real_guarded_step,
    verify_erasure_oracle,
)
from typeconfguard.effect_checker import (
    EffectTreeCheckResult,
    certify_effect_tree_ref,
)
from typeconfguard.ir import (
    BoundaryGuardWrapper,
    CapGrade,
    EffTree,
    HostState,
    LockGrade,
    RuntimePayload,
    SchemaAuditReport,
    SecLabel,
    TypeConfCert,
    pack_boundary_flags,
)
from typeconfguard.native_bridge import NativeCore, get_native_core
from typeconfguard.schema_auditor import (
    audit_mcp_directory_readonly,
    audit_mcp_schema_dict,
    audit_mcp_schema_file,
    synthesize_boundary_guard_from_dict,
    validate_arguments_strict,
)
from typeconfguard.verify import verify_cert as _verify_cert

CallHandler = Callable[[HostState, dict[str, Any]], tuple[HostState, Any]]


@dataclass(frozen=True)
class GuardDecision:
    """Fail-closed verdict returned by `guard_call`."""

    allowed: bool
    outcome: Literal["accepted", "type_trap"]
    reason: str | None
    attack_id: str | None
    state: HostState
    result: Any
    step_emulation_exact: bool
    cert_digest: str


def audit_mcp_schema(
    schema_or_path: dict[str, Any] | Path | str,
    *,
    server_name: str = "local",
) -> SchemaAuditReport:
    """Audit an MCP tool JSON schema (dict or read-only file path)."""
    if isinstance(schema_or_path, (str, Path)):
        _, rep = audit_mcp_schema_file(schema_or_path)
        return rep
    return audit_mcp_schema_dict(schema_or_path, server_name=server_name)


def audit_mcp_directory(
    mcp_dir: Path | str,
) -> tuple[list[SchemaAuditReport], list[BoundaryGuardWrapper]]:
    """Strictly read-only audit and wrapper synthesis over an MCP schema directory."""
    return audit_mcp_directory_readonly(mcp_dir)


def synthesize_boundary_guard(
    schema_or_path: dict[str, Any] | Path | str,
    *,
    server_name: str = "local",
    expected_tag: int | None = None,
    sink_label: SecLabel | None = None,
    forbid_reentrant: bool = True,
    cap_budget: CapGrade | None = None,
    lock_grade: LockGrade | None = None,
    residual_grade: CapGrade | None = None,
    residual_lock: LockGrade | None = None,
) -> BoundaryGuardWrapper:
    """Synthesize a certified fail-closed runtime boundary wrapper."""
    if isinstance(schema_or_path, (str, Path)):
        raw, rep = audit_mcp_schema_file(schema_or_path)
        return synthesize_boundary_guard_from_dict(
            raw,
            server_name=rep.server_name,
            source_relpath=rep.source_relpath,
            expected_tag=expected_tag,
            sink_label=sink_label,
            forbid_reentrant=forbid_reentrant,
            cap_budget=cap_budget,
            lock_grade=lock_grade,
            residual_grade=residual_grade,
            residual_lock=residual_lock,
        )
    return synthesize_boundary_guard_from_dict(
        schema_or_path,
        server_name=server_name,
        expected_tag=expected_tag,
        sink_label=sink_label,
        forbid_reentrant=forbid_reentrant,
        cap_budget=cap_budget,
        lock_grade=lock_grade,
        residual_grade=residual_grade,
        residual_lock=residual_lock,
    )


def certify_effect_tree(
    cap_budget: CapGrade,
    tree: EffTree,
    *,
    use_native: bool = True,
    core: NativeCore | None = None,
) -> EffectTreeCheckResult:
    """Certify a flexibly graded EffTree against cap_budget & strict ascending LockGrade."""
    ref = certify_effect_tree_ref(cap_budget, tree)
    if use_native:
        native = core if core is not None else get_native_core()
        cpp = native.verify_effect_tree(tree, cap_budget)
        if (
            cpp["summary_mask"] != ref.summary.mask
            or cpp["summary_cost"] != ref.summary.cost
            or cpp["cap_ok"] != ref.cap_ok
            or cpp["lock_ok"] != ref.lock_ok
        ):
            raise RuntimeError("Native C++20/AVX-512F and Python reference effect-tree mismatch")
    return ref


def verify_cert(
    cert: TypeConfCert,
    *,
    core: NativeCore | None = None,
    verify_z3: bool = True,
) -> dict[str, Any]:
    """Verify a TypeConfCert fail-closed across SHA-256, C++20/AVX-512F, Z3, and Erasure."""
    return _verify_cert(cert, core=core, verify_z3=verify_z3)


def _node_only_cap_summary(tree: EffTree) -> CapGrade:
    """Compute CapGrade summary ignoring leaf residual grades (for ATK-08 attribution)."""
    if tree.kind == "leaf":
        return CapGrade.one()
    child_acc = CapGrade.one()
    for ch in tree.children:
        child_acc = child_acc.join(_node_only_cap_summary(ch))
    return tree.cap.mul(child_acc)


def guard_call(
    wrapper: BoundaryGuardWrapper,
    arguments: Any,
    *,
    state: HostState | None = None,
    actual_tag: int | None = None,
    payload_label: SecLabel | None = None,
    is_reentrant: bool = False,
    requested_cap: CapGrade | None = None,
    requested_lock: LockGrade | None = None,
    current_lock: LockGrade | None = None,
    effect_tree: EffTree | None = None,
    sample_path: Sequence[int] | None = None,
    observed_runtime_ops: list[int] | None = None,
    cert_override: TypeConfCert | None = None,
    handler: CallHandler | None = None,
    use_native: bool = True,
    core: NativeCore | None = None,
) -> GuardDecision:
    """Execute an MCP tool or smart-contract call through the fail-closed TypeConfGuard boundary.

    Guarantees ZERO state mutation on any rejected call (`TypeTrap`).
    """
    st0 = state if state is not None else HostState()
    active_cert = cert_override if cert_override is not None else wrapper.cert
    native = (core if core is not None else get_native_core()) if use_native else None

    def _trap(attack_id: str, reason: str, emulation_exact: bool = True) -> GuardDecision:
        return GuardDecision(
            allowed=False,
            outcome="type_trap",
            reason=reason,
            attack_id=attack_id,
            state=st0,
            result=None,
            step_emulation_exact=emulation_exact,
            cert_digest=active_cert.sha256_digest,
        )

    # 1. Fail-closed SHA-256 certificate integrity check (ATK-12)
    cert_verdict = _verify_cert(active_cert, core=native, verify_z3=False)
    if not cert_verdict["ok"]:
        atk = "ATK-12" if cert_verdict.get("tamper_detected") else "CERT_INVALID"
        return _trap(atk, str(cert_verdict.get("reason") or "Certificate rejected fail-closed"))

    # 2. Strict closed-schema and zero-coercion JSON argument check (ATK-09, ATK-10)
    args_ok, args_err = validate_arguments_strict(wrapper, arguments)
    if not args_ok:
        err_msg = args_err or "Invalid arguments"
        atk_id = "ATK-10" if err_msg.startswith("ATK-10") else "ATK-09"
        return _trap(atk_id, err_msg)

    # 3. Real-Ideal BoundaryCheck across C++20/AVX-512F + Real VM + Ideal Emulator (ATK-01..ATK-04)
    spec = wrapper.boundary_spec
    tag = spec.expected_tag if actual_tag is None else actual_tag
    plabel = spec.sink_label if payload_label is None else payload_label
    payload = RuntimePayload(
        actual_tag=tag,
        payload_label=plabel,
        is_reentrant=is_reentrant,
        payload_value=len(arguments),
    )

    real_out = real_guarded_step(
        spec,
        lambda s, p: (
            HostState(s.state_hash + p.payload_value, s.locked, s.step_count + 1),
            p.payload_value,
        ),
        st0,
        payload,
    )
    ideal_act = emulate_real_attacker(spec, st0, payload)
    ideal_out = ideal_step(
        lambda s, p: (
            HostState(s.state_hash + p.payload_value, s.locked, s.step_count + 1),
            p.payload_value,
        ),
        st0,
        ideal_act,
    )
    emulation_exact = real_out == ideal_out

    cpp_allowed = True
    if native is not None:
        packed = pack_boundary_flags(spec, st0.locked, payload)
        admitted, _ = native.check_boundary_batch(
            [spec.expected_tag], [payload.actual_tag], [packed]
        )
        cpp_allowed = admitted == 1

    vm_allowed = real_out.kind == "accepted"
    if not emulation_exact or (native is not None and cpp_allowed != vm_allowed):
        return _trap(
            "ORACLE_DIVERGENCE",
            "Fail-closed: native/VM real-ideal boundary oracle divergence",
            emulation_exact=False,
        )

    if not vm_allowed:
        if payload.actual_tag != spec.expected_tag:
            return _trap(
                "ATK-01",
                f"Type tag mismatch: expected {spec.expected_tag}, got {payload.actual_tag}",
            )
        if int(payload.payload_label.taint) > int(spec.sink_label.taint):
            return _trap(
                "ATK-06",
                "IFC taint escalation blocked: untrusted payload cannot enter trusted sink",
            )
        if int(payload.payload_label.conf) > int(spec.sink_label.conf):
            return _trap(
                "ATK-07",
                "IFC confidentiality leak blocked: high-conf secret cannot flow to low sink",
            )
        if spec.forbid_reentrant and st0.locked and payload.is_reentrant:
            return _trap(
                "ATK-02",
                "Reentrancy blocked fail-closed while critical section locked=True",
            )
        return _trap("BOUNDARY_TRAP", "BoundaryCheck rejected call fail-closed")

    # 4. CapGrade POM, strict ascending LockGrade, & Residual Leaf check (ATK-03..05, ATK-08)
    active_tree = effect_tree if effect_tree is not None else wrapper.effect_tree
    tree_chk = certify_effect_tree(
        wrapper.cap_budget, active_tree, use_native=use_native, core=native
    )

    if not tree_chk.lock_ok:
        return _trap("ATK-05", "Lock-order inversion or malformed interval in effect tree")

    if current_lock is not None or requested_lock is not None:
        cur_lk = current_lock if current_lock is not None else LockGrade.empty()
        req_lk = requested_lock if requested_lock is not None else wrapper.lock_grade
        if cur_lk.seq(req_lk) is None:
            return _trap(
                "ATK-05",
                f"Lock-order inversion blocked: {cur_lk.to_dict()} -> {req_lk.to_dict()}",
            )

    if requested_cap is not None:
        py_cap_ok = requested_cap.le(wrapper.cap_budget)
        if native is not None:
            passed_cnt, _ = native.verify_cap_pom_batch(
                [requested_cap.mask],
                [requested_cap.cost],
                [wrapper.cap_budget.mask],
                [wrapper.cap_budget.cost],
            )
            if (passed_cnt == 1) != py_cap_ok:
                return _trap("ORACLE_DIVERGENCE", "Native CapGrade POM disagreed with Python ref")
        if not py_cap_ok:
            if (requested_cap.mask & ~wrapper.cap_budget.mask) != 0:
                return _trap(
                    "ATK-03",
                    f"Capability escalation: mask 0x{requested_cap.mask:x} exceeds "
                    f"budget 0x{wrapper.cap_budget.mask:x}",
                )
            return _trap(
                "ATK-04",
                f"Cost budget overflow: cost {requested_cap.cost} exceeds "
                f"budget {wrapper.cap_budget.cost}",
            )

    if not tree_chk.cap_ok:
        node_only = _node_only_cap_summary(active_tree)
        if node_only.le(wrapper.cap_budget):
            return _trap(
                "ATK-08",
                "Hidden residual continuation leaf breaches CapGrade budget "
                f"(summary=0x{tree_chk.summary.mask:x}/{tree_chk.summary.cost}, "
                f"budget=0x{wrapper.cap_budget.mask:x}/{wrapper.cap_budget.cost})",
            )
        if (tree_chk.summary.mask & ~wrapper.cap_budget.mask) != 0:
            return _trap(
                "ATK-03",
                f"Effect tree capability escalation: 0x{tree_chk.summary.mask:x} "
                f"not subset of 0x{wrapper.cap_budget.mask:x}",
            )
        return _trap(
            "ATK-04",
            f"Effect tree cost overflow: {tree_chk.summary.cost} > {wrapper.cap_budget.cost}",
        )

    # 5. Live Grade-Erasure Commutation Oracle (ATK-11)
    active_path = list(sample_path) if sample_path is not None else list(active_cert.sample_path)
    erasure = verify_erasure_oracle(
        active_tree,
        wrapper.cap_budget,
        active_path,
        observed_runtime_ops=observed_runtime_ops,
    )
    if not erasure.erasure_match:
        return _trap(
            "ATK-11",
            f"Grade-erasure divergence: expected erased ops {erasure.erased_ops}, "
            f"observed {observed_runtime_ops}",
        )

    # 6. Admitted execution
    if handler is not None:
        next_state, out_val = handler(st0, arguments)
    else:
        next_state = HostState(
            state_hash=st0.state_hash + len(arguments) + 1,
            locked=st0.locked,
            step_count=st0.step_count + 1,
        )
        out_val = {"tool": wrapper.tool_name, "arguments": arguments, "status": "ok"}

    return GuardDecision(
        allowed=True,
        outcome="accepted",
        reason=None,
        attack_id=None,
        state=next_state,
        result=out_val,
        step_emulation_exact=True,
        cert_digest=active_cert.sha256_digest,
    )
