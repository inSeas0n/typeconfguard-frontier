"""Intermediate representation (IR) for TypeConfGuard v1.0.0.

All types mirror the Pure-Init Lean 4.37.0 proof tower (`lean/TypeConfGuard/*.lean`)
and the C++20/AVX-512F native ABI (`csrc/typeconfguard_core.h`) bit-for-bit.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from enum import IntEnum
from typing import Any, Literal

U64_MAX = (1 << 64) - 1

# Canonical 64-bit capability bitmask flags
CAP_NONE = 0
CAP_READ = 1 << 0
CAP_WRITE = 1 << 1
CAP_EXEC = 1 << 2
CAP_NET = 1 << 3
CAP_STATE_MUTATE = 1 << 4
CAP_ADMIN = 1 << 5
CAP_CALLBACK = 1 << 6
CAP_CRYPTO_SIGN = 1 << 7

CAP_NAMES: dict[int, str] = {
    CAP_READ: "READ",
    CAP_WRITE: "WRITE",
    CAP_EXEC: "EXEC",
    CAP_NET: "NET",
    CAP_STATE_MUTATE: "STATE_MUTATE",
    CAP_ADMIN: "ADMIN",
    CAP_CALLBACK: "CALLBACK",
    CAP_CRYPTO_SIGN: "CRYPTO_SIGN",
}


class Conf(IntEnum):
    """IFC confidentiality axis: LOW (0) <= HIGH (1)."""

    LOW = 0
    HIGH = 1


class Taint(IntEnum):
    """IFC integrity/taint axis: TRUSTED (0) <= UNTRUSTED (1)."""

    TRUSTED = 0
    UNTRUSTED = 1


@dataclass(frozen=True)
class SecLabel:
    """Two-axis IFC security label (conf, taint)."""

    conf: Conf = Conf.LOW
    taint: Taint = Taint.TRUSTED

    @classmethod
    def bot(cls) -> SecLabel:
        return cls(Conf.LOW, Taint.TRUSTED)

    @classmethod
    def top(cls) -> SecLabel:
        return cls(Conf.HIGH, Taint.UNTRUSTED)

    def flow_le(self, other: SecLabel) -> bool:
        return int(self.conf) <= int(other.conf) and int(self.taint) <= int(other.taint)

    def join(self, other: SecLabel) -> SecLabel:
        return SecLabel(
            Conf(max(int(self.conf), int(other.conf))),
            Taint(max(int(self.taint), int(other.taint))),
        )

    def meet(self, other: SecLabel) -> SecLabel:
        return SecLabel(
            Conf(min(int(self.conf), int(other.conf))),
            Taint(min(int(self.taint), int(other.taint))),
        )

    def to_dict(self) -> dict[str, int]:
        return {"conf": int(self.conf), "taint": int(self.taint)}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SecLabel:
        return cls(Conf(int(data["conf"])), Taint(int(data["taint"])))


@dataclass(frozen=True)
class BoundarySpec:
    """Trusted host / smart-contract boundary policy."""

    expected_tag: int
    sink_label: SecLabel = field(default_factory=SecLabel.bot)
    forbid_reentrant: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "expected_tag": self.expected_tag,
            "sink_conf": int(self.sink_label.conf),
            "sink_taint": int(self.sink_label.taint),
            "forbid_reentrant": self.forbid_reentrant,
        }


@dataclass(frozen=True)
class RuntimePayload:
    """Concrete runtime payload crossing an untrusted MCP/contract boundary."""

    actual_tag: int
    payload_label: SecLabel = field(default_factory=SecLabel.bot)
    is_reentrant: bool = False
    payload_value: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "actual_tag": self.actual_tag,
            "payload_conf": int(self.payload_label.conf),
            "payload_taint": int(self.payload_label.taint),
            "is_reentrant": self.is_reentrant,
            "payload_value": self.payload_value,
        }


@dataclass(frozen=True)
class HostState:
    """Trusted host or smart-contract execution state."""

    state_hash: int = 0
    locked: bool = False
    step_count: int = 0


def pack_boundary_flags(spec: BoundarySpec, locked: bool, payload: RuntimePayload) -> int:
    """Pack IFC/reentrancy flags into exact 64-bit layout for C++20/AVX-512F ABI."""
    flags = 0
    if int(spec.sink_label.conf):
        flags |= 1 << 0
    if int(spec.sink_label.taint):
        flags |= 1 << 1
    if spec.forbid_reentrant:
        flags |= 1 << 2
    if locked:
        flags |= 1 << 3
    if int(payload.payload_label.conf):
        flags |= 1 << 4
    if int(payload.payload_label.taint):
        flags |= 1 << 5
    if payload.is_reentrant:
        flags |= 1 << 6
    return flags


@dataclass(frozen=True)
class CapGrade:
    """Capability-Budget POM element: 64-bit capability mask + non-negative cost."""

    mask: int
    cost: int

    def __post_init__(self) -> None:
        if self.mask < 0 or self.mask > U64_MAX:
            raise ValueError(f"CapGrade mask out of uint64 range: {self.mask}")
        if self.cost < 0:
            raise ValueError(f"CapGrade cost must be non-negative: {self.cost}")

    @classmethod
    def one(cls) -> CapGrade:
        return cls(0, 0)

    def mul(self, other: CapGrade) -> CapGrade:
        return CapGrade(self.mask | other.mask, self.cost + other.cost)

    def join(self, other: CapGrade) -> CapGrade:
        return CapGrade(self.mask | other.mask, max(self.cost, other.cost))

    def le(self, other: CapGrade) -> bool:
        return (self.mask & (~other.mask & U64_MAX)) == 0 and self.cost <= other.cost

    def to_dict(self) -> dict[str, int]:
        return {"mask": self.mask, "cost": self.cost}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CapGrade:
        return cls(mask=int(data["mask"]), cost=int(data["cost"]))


@dataclass(frozen=True)
class LockGrade:
    """Typed POM lock-order interval: 'empty' or 'span' [lo, hi] with lo <= hi."""

    kind: Literal["empty", "span"]
    lo: int = 0
    hi: int = 0

    @classmethod
    def empty(cls) -> LockGrade:
        return cls("empty", 0, 0)

    @classmethod
    def span(cls, lo: int, hi: int) -> LockGrade:
        return cls("span", lo, hi)

    def wf(self) -> bool:
        if self.kind == "empty":
            return True
        return self.lo >= 0 and self.hi >= 0 and self.lo <= self.hi

    def seq(self, other: LockGrade) -> LockGrade | None:
        if self.kind == "empty" and other.kind == "empty":
            return LockGrade.empty()
        if self.kind == "empty" and other.kind == "span":
            return other if other.wf() else None
        if self.kind == "span" and other.kind == "empty":
            return self if self.wf() else None
        if self.wf() and other.wf() and self.hi < other.lo:
            return LockGrade.span(self.lo, other.hi)
        return None

    def le(self, other: LockGrade) -> bool:
        if self.kind == "empty":
            return other.wf()
        if other.kind == "empty":
            return False
        return other.lo <= self.lo and self.hi <= other.hi and self.lo <= self.hi

    def to_dict(self) -> dict[str, Any]:
        return {"kind": self.kind, "lo": self.lo, "hi": self.hi}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> LockGrade:
        kind = str(data["kind"])
        if kind == "empty":
            return cls.empty()
        if kind == "span":
            return cls.span(int(data["lo"]), int(data["hi"]))
        raise ValueError(f"Unknown LockGrade kind: {kind!r}")


@dataclass(frozen=True)
class EffTree:
    """Flexibly graded effect tree with residual continuation grades at every leaf."""

    kind: Literal["leaf", "node"]
    cap: CapGrade
    lock: LockGrade = field(default_factory=LockGrade.empty)
    op_id: int = 0
    children: tuple[EffTree, ...] = ()

    @classmethod
    def leaf(cls, residual: CapGrade, lock_residual: LockGrade | None = None) -> EffTree:
        return cls(
            kind="leaf",
            cap=residual,
            lock=lock_residual if lock_residual is not None else LockGrade.empty(),
            op_id=0,
            children=(),
        )

    @classmethod
    def node(
        cls,
        op_id: int,
        op_grade: CapGrade,
        children: list[EffTree] | tuple[EffTree, ...],
        op_lock: LockGrade | None = None,
    ) -> EffTree:
        return cls(
            kind="node",
            cap=op_grade,
            lock=op_lock if op_lock is not None else LockGrade.empty(),
            op_id=op_id,
            children=tuple(children),
        )

    def to_dict(self) -> dict[str, Any]:
        if self.kind == "leaf":
            return {
                "kind": "leaf",
                "cap": self.cap.to_dict(),
                "lock": self.lock.to_dict(),
            }
        return {
            "kind": "node",
            "op_id": self.op_id,
            "cap": self.cap.to_dict(),
            "lock": self.lock.to_dict(),
            "children": [c.to_dict() for c in self.children],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> EffTree:
        kind = str(data["kind"])
        cap = CapGrade.from_dict(data["cap"])
        lock = LockGrade.from_dict(data["lock"])
        if kind == "leaf":
            return cls.leaf(cap, lock)
        if kind == "node":
            children = tuple(cls.from_dict(c) for c in data.get("children", []))
            return cls.node(int(data["op_id"]), cap, children, lock)
        raise ValueError(f"Unknown EffTree kind: {kind!r}")

    def flatten_for_c(self) -> tuple[list[dict[str, int]], list[int]]:
        """Flatten tree into pre-order C-ABI node array and child_indices array."""
        nodes: list[dict[str, int]] = []
        child_indices: list[int] = []

        def _visit(t: EffTree) -> int:
            idx = len(nodes)
            nodes.append(
                {
                    "kind": 0 if t.kind == "leaf" else 1,
                    "op_id": t.op_id,
                    "cap_mask": t.cap.mask,
                    "cap_cost": t.cap.cost,
                    "lock_kind": 0 if t.lock.kind == "empty" else 1,
                    "first_child": 0,
                    "lock_lo": t.lock.lo,
                    "lock_hi": t.lock.hi,
                    "child_count": len(t.children) if t.kind == "node" else 0,
                }
            )
            if t.kind == "node" and t.children:
                cids = [_visit(ch) for ch in t.children]
                first = len(child_indices)
                child_indices.extend(cids)
                nodes[idx]["first_child"] = first
            return idx

        _visit(self)
        return nodes, child_indices


@dataclass(frozen=True)
class UngradedTree:
    """Erased runtime effect tree containing only op_id and branch structure."""

    kind: Literal["leaf", "node"]
    op_id: int = 0
    children: tuple[UngradedTree, ...] = ()

    @classmethod
    def leaf(cls) -> UngradedTree:
        return cls("leaf", 0, ())

    @classmethod
    def node(cls, op_id: int, children: tuple[UngradedTree, ...]) -> UngradedTree:
        return cls("node", op_id, children)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON bytes for hashing and certificates."""
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return text.encode("utf-8")


@dataclass(frozen=True)
class TypeConfCert:
    """Proof-carrying certificate binding boundary spec, effect tree, budget, and SHA-256."""

    cert_id: str
    tool_name: str
    boundary_spec: BoundarySpec
    cap_budget: CapGrade
    effect_tree: EffTree
    sample_path: tuple[int, ...] = ()
    summary_cap: CapGrade = field(default_factory=CapGrade.one)
    lock_ok: bool = False
    cap_ok: bool = False
    sha256_digest: str = ""

    def payload_dict(self) -> dict[str, Any]:
        return {
            "cert_id": self.cert_id,
            "tool_name": self.tool_name,
            "boundary_spec": self.boundary_spec.to_dict(),
            "cap_budget": self.cap_budget.to_dict(),
            "effect_tree": self.effect_tree.to_dict(),
            "sample_path": list(self.sample_path),
            "summary_cap": self.summary_cap.to_dict(),
            "lock_ok": self.lock_ok,
            "cap_ok": self.cap_ok,
        }

    def compute_digest(self) -> str:
        return hashlib.sha256(canonical_json_bytes(self.payload_dict())).hexdigest()

    def with_digest(self) -> TypeConfCert:
        digest = self.compute_digest()
        return TypeConfCert(
            cert_id=self.cert_id,
            tool_name=self.tool_name,
            boundary_spec=self.boundary_spec,
            cap_budget=self.cap_budget,
            effect_tree=self.effect_tree,
            sample_path=self.sample_path,
            summary_cap=self.summary_cap,
            lock_ok=self.lock_ok,
            cap_ok=self.cap_ok,
            sha256_digest=digest,
        )

    def to_dict(self) -> dict[str, Any]:
        d = self.payload_dict()
        d["sha256_digest"] = self.sha256_digest
        return d


@dataclass(frozen=True)
class SchemaFinding:
    """Single static type-confusion or security finding on an MCP/ABI schema."""

    code: str
    severity: Literal["critical", "high", "medium", "low"]
    field_path: str
    message: str

    def to_dict(self) -> dict[str, str]:
        return {
            "code": self.code,
            "severity": self.severity,
            "field_path": self.field_path,
            "message": self.message,
        }


@dataclass(frozen=True)
class SchemaAuditReport:
    """Static audit report for an MCP tool schema or smart-contract ABI."""

    tool_name: str
    server_name: str
    source_relpath: str
    property_count: int
    required_count: int
    closed_schema: bool
    inferred_cap_mask: int
    inferred_cost: int
    inferred_sink_label: SecLabel
    findings: tuple[SchemaFinding, ...]
    risk_score: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "tool_name": self.tool_name,
            "server_name": self.server_name,
            "source_relpath": self.source_relpath,
            "property_count": self.property_count,
            "required_count": self.required_count,
            "closed_schema": self.closed_schema,
            "inferred_cap_mask": self.inferred_cap_mask,
            "inferred_cost": self.inferred_cost,
            "inferred_sink_label": self.inferred_sink_label.to_dict(),
            "finding_count": len(self.findings),
            "findings": [f.to_dict() for f in self.findings],
            "risk_score": self.risk_score,
        }


@dataclass(frozen=True)
class BoundaryGuardWrapper:
    """Certified fail-closed runtime boundary wrapper synthesized for an MCP tool or contract."""

    tool_name: str
    server_name: str
    boundary_spec: BoundarySpec
    allowed_fields: dict[str, dict[str, Any]]
    required_fields: frozenset[str]
    strict_closed_schema: bool
    cap_budget: CapGrade
    lock_grade: LockGrade
    effect_tree: EffTree
    cert: TypeConfCert
    audit_report: SchemaAuditReport

    def to_dict(self) -> dict[str, Any]:
        return {
            "tool_name": self.tool_name,
            "server_name": self.server_name,
            "boundary_spec": self.boundary_spec.to_dict(),
            "allowed_fields": self.allowed_fields,
            "required_fields": sorted(self.required_fields),
            "strict_closed_schema": self.strict_closed_schema,
            "cap_budget": self.cap_budget.to_dict(),
            "lock_grade": self.lock_grade.to_dict(),
            "cert": self.cert.to_dict(),
        }
