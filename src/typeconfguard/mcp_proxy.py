"""Zero-Dependency JSON-RPC 2.0 MCP Firewall Proxy.

Intercepts `tools/call` requests, enforces synthesized certified boundary wrappers,
session-level CapGrade POM budgets, strict ascending LockGrade deadlock-freedom,
real-ideal reentrancy/IFC/tag checks, grade-erasure commutation, and SHA-256
certificate verification. Every rejected request returns deterministic JSON-RPC
error `-32001` with strictly zero host or session state mutation.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, TextIO

from typeconfguard.ir import (
    BoundaryGuardWrapper,
    CapGrade,
    Conf,
    EffTree,
    HostState,
    LockGrade,
    SecLabel,
    Taint,
    TypeConfCert,
)
from typeconfguard.schema_auditor import audit_mcp_directory_readonly
from typeconfguard.shim import CallHandler, guard_call

ERR_TYPE_TRAP = -32001
ERR_INVALID_REQUEST = -32600
ERR_METHOD_NOT_FOUND = -32601


class MCPFirewallProxy:
    """Stateful fail-closed JSON-RPC 2.0 firewall for MCP tool invocations."""

    def __init__(
        self,
        *,
        session_cap_budget: CapGrade | None = None,
        initial_state: HostState | None = None,
        use_native: bool = True,
    ) -> None:
        self.wrappers: dict[str, BoundaryGuardWrapper] = {}
        self.handlers: dict[str, CallHandler] = {}
        self.host_state: HostState = initial_state if initial_state is not None else HostState()
        self.session_cap_budget: CapGrade | None = session_cap_budget
        self.session_cap_used: CapGrade = CapGrade.one()
        self.session_lock: LockGrade = LockGrade.empty()
        self.use_native: bool = use_native
        self.audit_log: list[dict[str, Any]] = []

    def register_tool(
        self,
        wrapper: BoundaryGuardWrapper,
        handler: CallHandler | None = None,
    ) -> None:
        self.wrappers[wrapper.tool_name] = wrapper
        if handler is not None:
            self.handlers[wrapper.tool_name] = handler

    def register_mcp_directory(self, mcp_dir: Path | str) -> int:
        """Strictly read-only load and wrap all MCP JSON schemas in `mcp_dir`."""
        _, wrappers = audit_mcp_directory_readonly(mcp_dir)
        for w in wrappers:
            key = f"{w.server_name}/{w.tool_name}"
            self.wrappers[key] = w
            if w.tool_name not in self.wrappers:
                self.wrappers[w.tool_name] = w
        return len(wrappers)

    def set_locked(self, locked: bool) -> None:
        self.host_state = HostState(
            state_hash=self.host_state.state_hash,
            locked=locked,
            step_count=self.host_state.step_count,
        )

    def set_session_lock(self, lock: LockGrade) -> None:
        self.session_lock = lock

    def reset_session(self) -> None:
        self.host_state = HostState()
        self.session_cap_used = CapGrade.one()
        self.session_lock = LockGrade.empty()

    def _error_response(
        self,
        req_id: Any,
        code: int,
        message: str,
        *,
        attack_id: str | None = None,
        tool_name: str | None = None,
        reason: str | None = None,
    ) -> dict[str, Any]:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {
                "code": code,
                "message": message,
                "data": {
                    "outcome": "type_trap",
                    "attack_id": attack_id,
                    "tool": tool_name,
                    "reason": reason or message,
                    "state_mutated": False,
                },
            },
        }

    def _parse_meta(
        self, meta: dict[str, Any]
    ) -> tuple[
        int | None,
        SecLabel | None,
        bool,
        CapGrade | None,
        LockGrade | None,
        EffTree | None,
        list[int] | None,
        list[int] | None,
        TypeConfCert | None,
        bool | None,
    ]:
        actual_tag = int(meta["actual_tag"]) if "actual_tag" in meta else None
        payload_label: SecLabel | None = None
        if isinstance(meta.get("payload_label"), dict):
            pl = meta["payload_label"]
            payload_label = SecLabel(Conf(int(pl["conf"])), Taint(int(pl["taint"])))
        is_reentrant = bool(meta.get("is_reentrant", False))

        requested_cap: CapGrade | None = None
        if isinstance(meta.get("requested_cap"), dict):
            requested_cap = CapGrade.from_dict(meta["requested_cap"])

        requested_lock: LockGrade | None = None
        if isinstance(meta.get("requested_lock"), dict):
            requested_lock = LockGrade.from_dict(meta["requested_lock"])

        effect_tree: EffTree | None = None
        if isinstance(meta.get("effect_tree"), dict):
            effect_tree = EffTree.from_dict(meta["effect_tree"])

        sample_path: list[int] | None = None
        if isinstance(meta.get("sample_path"), list):
            sample_path = [int(x) for x in meta["sample_path"]]

        observed_ops: list[int] | None = None
        if isinstance(meta.get("observed_runtime_ops"), list):
            observed_ops = [int(x) for x in meta["observed_runtime_ops"]]

        cert_override: TypeConfCert | None = None
        if isinstance(meta.get("cert_override"), TypeConfCert):
            cert_override = meta["cert_override"]

        locked_override: bool | None = bool(meta["locked"]) if "locked" in meta else None
        return (
            actual_tag,
            payload_label,
            is_reentrant,
            requested_cap,
            requested_lock,
            effect_tree,
            sample_path,
            observed_ops,
            cert_override,
            locked_override,
        )

    def handle_request(self, request: dict[str, Any]) -> dict[str, Any]:
        """Process one JSON-RPC 2.0 MCP message fail-closed."""
        if not isinstance(request, dict) or request.get("jsonrpc") != "2.0":
            return self._error_response(None, ERR_INVALID_REQUEST, "Invalid JSON-RPC 2.0 envelope")

        req_id = request.get("id")
        method = request.get("method")
        params = request.get("params")

        if method == "initialize":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": "2025-11-25",
                    "serverInfo": {"name": "typeconfguard-mcp-proxy", "version": "1.0.0"},
                    "capabilities": {"tools": {}},
                },
            }

        if method == "tools/list":
            tools = [
                {
                    "name": name,
                    "cert_digest": w.cert.sha256_digest,
                    "cap_budget": w.cap_budget.to_dict(),
                }
                for name, w in sorted(self.wrappers.items())
            ]
            return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": tools}}

        if method != "tools/call":
            return self._error_response(
                req_id, ERR_METHOD_NOT_FOUND, f"Unsupported method: {method!r}"
            )

        if not isinstance(params, dict) or not isinstance(params.get("name"), str):
            return self._error_response(
                req_id,
                ERR_TYPE_TRAP,
                "TypeConfGuard TypeTrap: malformed tools/call params",
                attack_id="ATK-09",
            )

        tool_name = params["name"]
        wrapper = self.wrappers.get(tool_name)
        if wrapper is None:
            return self._error_response(
                req_id,
                ERR_TYPE_TRAP,
                f"TypeConfGuard TypeTrap: unregistered tool '{tool_name}'",
                attack_id="ATK-01",
                tool_name=tool_name,
            )

        arguments = params.get("arguments")
        raw_meta = params.get("_meta")
        meta: dict[str, Any] = raw_meta if isinstance(raw_meta, dict) else {}
        (
            actual_tag,
            payload_label,
            is_reentrant,
            requested_cap,
            requested_lock,
            effect_tree,
            sample_path,
            observed_ops,
            cert_override,
            locked_override,
        ) = self._parse_meta(meta)

        call_state = (
            HostState(
                self.host_state.state_hash,
                locked_override,
                self.host_state.step_count,
            )
            if locked_override is not None
            else self.host_state
        )

        # Check cumulative session CapGrade budget before executing
        eff_cap = requested_cap if requested_cap is not None else wrapper.cert.summary_cap
        projected_session_cap = self.session_cap_used.mul(eff_cap)
        if self.session_cap_budget is not None and not projected_session_cap.le(
            self.session_cap_budget
        ):
            atk = (
                "ATK-03"
                if (projected_session_cap.mask & ~self.session_cap_budget.mask) != 0
                else "ATK-04"
            )
            reason = (
                f"Session CapGrade budget exceeded: projected={projected_session_cap.to_dict()}, "
                f"budget={self.session_cap_budget.to_dict()}"
            )
            self.audit_log.append(
                {"tool": tool_name, "outcome": "type_trap", "attack_id": atk, "reason": reason}
            )
            return self._error_response(
                req_id,
                ERR_TYPE_TRAP,
                f"TypeConfGuard TypeTrap ({atk}): {reason}",
                attack_id=atk,
                tool_name=tool_name,
                reason=reason,
            )

        # Enforce guard_call (full real-ideal boundary + CapGrade + LockGrade + erasure + SHA-256)
        decision = guard_call(
            wrapper,
            arguments,
            state=call_state,
            actual_tag=actual_tag,
            payload_label=payload_label,
            is_reentrant=is_reentrant,
            requested_cap=requested_cap,
            requested_lock=requested_lock,
            current_lock=self.session_lock if requested_lock is not None else None,
            effect_tree=effect_tree,
            sample_path=sample_path,
            observed_runtime_ops=observed_ops,
            cert_override=cert_override,
            handler=self.handlers.get(tool_name),
            use_native=self.use_native,
        )

        if not decision.allowed:
            self.audit_log.append(
                {
                    "tool": tool_name,
                    "outcome": "type_trap",
                    "attack_id": decision.attack_id,
                    "reason": decision.reason,
                }
            )
            return self._error_response(
                req_id,
                ERR_TYPE_TRAP,
                f"TypeConfGuard TypeTrap ({decision.attack_id}): {decision.reason}",
                attack_id=decision.attack_id,
                tool_name=tool_name,
                reason=decision.reason,
            )

        # Commit state transitions strictly AFTER full certification passes
        self.host_state = HostState(
            state_hash=decision.state.state_hash,
            locked=self.host_state.locked,
            step_count=decision.state.step_count,
        )
        self.session_cap_used = projected_session_cap
        if requested_lock is not None:
            next_lk = self.session_lock.seq(requested_lock)
            if next_lk is not None:
                self.session_lock = next_lk

        self.audit_log.append(
            {
                "tool": tool_name,
                "outcome": "accepted",
                "cert_digest": decision.cert_digest,
            }
        )
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "outcome": "accepted",
                "cert_digest": decision.cert_digest,
                "step_count": self.host_state.step_count,
                "content": decision.result,
            },
        }

    def serve_stdio(
        self,
        stdin: TextIO | None = None,
        stdout: TextIO | None = None,
    ) -> int:
        """Serve line-delimited JSON-RPC 2.0 MCP messages over stdio."""
        inp = stdin if stdin is not None else sys.stdin
        out = stdout if stdout is not None else sys.stdout
        processed = 0
        for raw_line in inp:
            line = raw_line.strip()
            if not line:
                continue
            try:
                req = json.loads(line)
            except json.JSONDecodeError as exc:
                resp = self._error_response(None, ERR_INVALID_REQUEST, f"JSON parse error: {exc}")
            else:
                resp = self.handle_request(req)
            out.write(json.dumps(resp, separators=(",", ":")) + "\n")
            out.flush()
            processed += 1
        return processed
