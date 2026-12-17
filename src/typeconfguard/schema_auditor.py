"""MCP JSON-Schema & Smart-Contract ABI type-confusion auditor and boundary-wrapper synthesizer.

All disk reads open files strictly read-only (`mode='r'`) with zero mutations.
Synthesized wrappers enforce:
  - Strict closed-schema rejection of undeclared keys (`ATK-10`),
  - Strict zero-coercion runtime value typing (`bool` never accepted as `int`,
    numeric strings never coerced to `int`/`number` — `ATK-09`, `ATK-01`),
  - Real-Ideal `BoundaryCheck` (expected tag, IFC conf/taint flow, reentrancy lock),
  - Certified flexibly graded `EffTree` + `CapGrade` + `LockGrade` + canonical SHA-256.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

from typeconfguard.effect_checker import certify_effect_tree_ref
from typeconfguard.ir import (
    CAP_ADMIN,
    CAP_CALLBACK,
    CAP_CRYPTO_SIGN,
    CAP_EXEC,
    CAP_NET,
    CAP_READ,
    CAP_STATE_MUTATE,
    CAP_WRITE,
    BoundaryGuardWrapper,
    BoundarySpec,
    CapGrade,
    Conf,
    EffTree,
    LockGrade,
    SchemaAuditReport,
    SchemaFinding,
    SecLabel,
    Taint,
    TypeConfCert,
)

_EXEC_PREFIXES = (
    "eval",
    "exec",
    "script",
    "command",
    "run_check",
    "shell",
    "cmd",
    "click",
    "fill",
)
_WRITE_PREFIXES = (
    "write",
    "edit",
    "propose",
    "update",
    "save",
    "upload",
    "clear",
    "delete",
    "set_",
    "restore",
)
_NET_PREFIXES = (
    "navigate",
    "url",
    "http",
    "network",
    "fetch",
    "open",
    "search_doc",
    "query",
)
_STATE_PREFIXES = (
    "open_run",
    "load_",
    "select_page",
    "close_page",
    "resize",
    "emulate",
    "transfer",
)
_INT_NAME_HINTS = ("id", "port", "index", "count", "limit", "timeout", "offset", "max", "min")


def _extract_param_schema(raw: dict[str, Any]) -> dict[str, Any]:
    """Support MCP tool files using either `parameters` or `inputSchema`."""
    if isinstance(raw.get("parameters"), dict):
        return raw["parameters"]
    if isinstance(raw.get("inputSchema"), dict):
        return raw["inputSchema"]
    return raw


def _deterministic_tag(server_name: str, tool_name: str) -> int:
    digest = hashlib.sha256(f"{server_name}:{tool_name}".encode()).digest()
    tag = int.from_bytes(digest[:4], "big") & 0x7FFFFFFF
    return tag if tag != 0 else 1


def _tokenize_identifiers(text: str) -> set[str]:
    """Split camelCase/snake_case/prose into lowercase tokens preserving compound prefixes."""
    spaced = re.sub(r"([a-z])([A-Z])", r"\1 \2", text).lower()
    raw_tokens = re.findall(r"[a-z0-9_]+", spaced)
    tokens: set[str] = set(raw_tokens)
    for tok in raw_tokens:
        for part in tok.split("_"):
            if part:
                tokens.add(part)
    return tokens


def _matches_prefix(tokens: set[str], prefixes: tuple[str, ...]) -> bool:
    return any(tok.startswith(pref) for tok in tokens for pref in prefixes)


def _infer_capabilities(
    tool_name: str,
    description: str,
    properties: dict[str, Any],
) -> tuple[int, int, SecLabel]:
    haystack = f"{tool_name} {description} {' '.join(properties.keys())}"
    tokens = _tokenize_identifiers(haystack)
    mask = CAP_READ
    cost = 1
    sink_label = SecLabel(Conf.LOW, Taint.TRUSTED)

    if _matches_prefix(tokens, _WRITE_PREFIXES):
        mask |= CAP_WRITE
        cost += 2
    if _matches_prefix(tokens, _EXEC_PREFIXES):
        mask |= CAP_EXEC
        cost += 4
    if _matches_prefix(tokens, _NET_PREFIXES):
        mask |= CAP_NET
        cost += 2
    if _matches_prefix(tokens, _STATE_PREFIXES):
        mask |= CAP_STATE_MUTATE
        cost += 2
    if _matches_prefix(tokens, ("admin", "privilege", "root")):
        mask |= CAP_ADMIN
        cost += 5
    if _matches_prefix(tokens, ("callback", "reent", "dialog")):
        mask |= CAP_CALLBACK
        cost += 3
    if _matches_prefix(tokens, ("sign", "secret", "token", "key", "password", "credential")):
        mask |= CAP_CRYPTO_SIGN
        cost += 3
        sink_label = SecLabel(Conf.HIGH, Taint.TRUSTED)

    return mask, cost, sink_label


def _scan_schema_object(
    schema: dict[str, Any],
    prefix: str,
    findings: list[SchemaFinding],
) -> None:
    if schema.get("type") == "object" or "properties" in schema:
        if schema.get("additionalProperties") is not False:
            findings.append(
                SchemaFinding(
                    code="OPEN_ADDITIONAL_PROPERTIES",
                    severity="high",
                    field_path=prefix or "$",
                    message=(
                        "Object schema permits undeclared additionalProperties "
                        "(parameter smuggling surface)."
                    ),
                )
            )
        props = schema.get("properties")
        if isinstance(props, dict):
            req = schema.get("required")
            if props and (not isinstance(req, list) or len(req) == 0):
                findings.append(
                    SchemaFinding(
                        code="MISSING_REQUIRED_FIELDS",
                        severity="low",
                        field_path=prefix or "$",
                        message="Object schema declares properties without required constraints.",
                    )
                )
            for prop_name, prop_spec in props.items():
                fp = f"{prefix}.{prop_name}" if prefix else prop_name
                if not isinstance(prop_spec, dict):
                    findings.append(
                        SchemaFinding(
                            code="UNTYPED_ANY_FIELD",
                            severity="critical",
                            field_path=fp,
                            message="Property schema is not a typed JSON-Schema object.",
                        )
                    )
                    continue
                _scan_property(prop_name, prop_spec, fp, findings)


def _scan_property(
    prop_name: str,
    spec: dict[str, Any],
    fp: str,
    findings: list[SchemaFinding],
) -> None:
    has_union = "anyOf" in spec or "oneOf" in spec
    ptype = spec.get("type")

    if has_union:
        findings.append(
            SchemaFinding(
                code="POLYMORPHIC_COERCION_SURFACE",
                severity="high",
                field_path=fp,
                message=(
                    "Polymorphic anyOf/oneOf field allows ambiguous runtime type coercion "
                    "without a strict tagged boundary guard."
                ),
            )
        )
    elif isinstance(ptype, list):
        findings.append(
            SchemaFinding(
                code="POLYMORPHIC_COERCION_SURFACE",
                severity="high",
                field_path=fp,
                message=f"Multi-type union {ptype!r} requires strict runtime tag discrimination.",
            )
        )
    elif ptype is None and "enum" not in spec and "const" not in spec:
        findings.append(
            SchemaFinding(
                code="UNTYPED_ANY_FIELD",
                severity="critical",
                field_path=fp,
                message="Field lacks an explicit JSON-Schema 'type' (arbitrary attacker value).",
            )
        )

    if ptype == "number":
        lname = prop_name.lower()
        if any(h in lname for h in _INT_NAME_HINTS):
            findings.append(
                SchemaFinding(
                    code="NUMERIC_FLOAT_INT_AMBIGUITY",
                    severity="medium",
                    field_path=fp,
                    message=(
                        "Identifier/index field uses float-allowing 'number' instead of 'integer'."
                    ),
                )
            )

    if ptype == "array":
        items = spec.get("items")
        if not isinstance(items, dict):
            findings.append(
                SchemaFinding(
                    code="UNTYPED_ANY_FIELD",
                    severity="high",
                    field_path=f"{fp}[]",
                    message="Array property lacks typed 'items' schema.",
                )
            )
        else:
            _scan_schema_object(items, f"{fp}[]", findings)
        if "maxItems" not in spec:
            findings.append(
                SchemaFinding(
                    code="UNBOUNDED_COLLECTION",
                    severity="low",
                    field_path=fp,
                    message="Array property omits 'maxItems' upper bound.",
                )
            )

    if ptype == "object":
        _scan_schema_object(spec, fp, findings)


def audit_mcp_schema_dict(
    raw_schema: dict[str, Any],
    *,
    server_name: str = "unknown",
    source_relpath: str = "<memory>",
) -> SchemaAuditReport:
    """Audit an in-memory MCP tool JSON schema dictionary for type-confusion risks."""
    tool_name = str(raw_schema.get("name", Path(source_relpath).stem))
    description = str(raw_schema.get("description", ""))
    params = _extract_param_schema(raw_schema)
    raw_props = params.get("properties")
    props: dict[str, Any] = raw_props if isinstance(raw_props, dict) else {}
    raw_req = params.get("required")
    required: list[Any] = raw_req if isinstance(raw_req, list) else []
    closed_schema = params.get("additionalProperties") is False

    findings: list[SchemaFinding] = []
    _scan_schema_object(params, "", findings)

    cap_mask, cost, sink_label = _infer_capabilities(tool_name, description, props)
    if (cap_mask & (CAP_EXEC | CAP_WRITE | CAP_ADMIN)) != 0:
        findings.append(
            SchemaFinding(
                code="PRIVILEGED_EXEC_OR_WRITE_SURFACE",
                severity="high",
                field_path="$",
                message=(
                    f"Tool exercises privileged capability mask 0x{cap_mask:x} "
                    "without a formal boundary or graded effect certificate."
                ),
            )
        )
    if "x-typeconfguard" not in raw_schema:
        findings.append(
            SchemaFinding(
                code="MISSING_EFFECT_AND_IFC_GRADES",
                severity="medium",
                field_path="$",
                message=(
                    "Schema omits TypeConfGuard IFC label, CapGrade, LockGrade, "
                    "and reentrancy annotations."
                ),
            )
        )

    sev_weight = {"critical": 30, "high": 15, "medium": 7, "low": 2}
    risk_score = min(100, sum(sev_weight[f.severity] for f in findings))
    return SchemaAuditReport(
        tool_name=tool_name,
        server_name=server_name,
        source_relpath=source_relpath,
        property_count=len(props),
        required_count=len(required),
        closed_schema=closed_schema,
        inferred_cap_mask=cap_mask,
        inferred_cost=cost,
        inferred_sink_label=sink_label,
        findings=tuple(findings),
        risk_score=risk_score,
    )


def audit_mcp_schema_file(
    path: Path | str,
    *,
    root_dir: Path | str | None = None,
) -> tuple[dict[str, Any], SchemaAuditReport]:
    """Strictly read-only audit of a single MCP tool JSON schema file."""
    p = Path(path)
    with p.open("r", encoding="utf-8") as fh:
        raw = json.load(fh)
    if not isinstance(raw, dict):
        raise ValueError(f"Expected JSON object in {p}")
    if root_dir is not None:
        rel = p.relative_to(Path(root_dir)).as_posix()
        server_name = rel.split("/")[0] if "/" in rel else p.parent.name
    else:
        rel = p.name
        server_name = p.parent.name or "local"
    return raw, audit_mcp_schema_dict(raw, server_name=server_name, source_relpath=rel)


def synthesize_boundary_guard_from_dict(
    raw_schema: dict[str, Any],
    *,
    server_name: str = "local",
    source_relpath: str = "<memory>",
    expected_tag: int | None = None,
    sink_label: SecLabel | None = None,
    forbid_reentrant: bool = True,
    op_cap: CapGrade | None = None,
    cap_budget: CapGrade | None = None,
    lock_grade: LockGrade | None = None,
    residual_grade: CapGrade | None = None,
    residual_lock: LockGrade | None = None,
) -> BoundaryGuardWrapper:
    """Synthesize a certified fail-closed runtime boundary wrapper for an MCP tool schema."""
    report = audit_mcp_schema_dict(
        raw_schema, server_name=server_name, source_relpath=source_relpath
    )
    params = _extract_param_schema(raw_schema)
    raw_props = params.get("properties")
    props: dict[str, Any] = raw_props if isinstance(raw_props, dict) else {}
    raw_req = params.get("required")
    required = frozenset(str(x) for x in (raw_req if isinstance(raw_req, list) else []))

    tag = (
        expected_tag
        if expected_tag is not None
        else _deterministic_tag(report.server_name, report.tool_name)
    )
    effective_sink = sink_label if sink_label is not None else report.inferred_sink_label
    spec = BoundarySpec(
        expected_tag=tag,
        sink_label=effective_sink,
        forbid_reentrant=forbid_reentrant,
    )

    eff_op_cap = (
        op_cap if op_cap is not None else CapGrade(report.inferred_cap_mask, report.inferred_cost)
    )
    res_cap = residual_grade if residual_grade is not None else CapGrade.one()
    op_lock = lock_grade if lock_grade is not None else LockGrade.span(1, 1)
    res_lock = residual_lock if residual_lock is not None else LockGrade.empty()

    tree = EffTree.node(
        op_id=tag,
        op_grade=eff_op_cap,
        op_lock=op_lock,
        children=[EffTree.leaf(res_cap, res_lock)],
    )
    effective_budget = cap_budget if cap_budget is not None else eff_op_cap.mul(res_cap)
    chk = certify_effect_tree_ref(effective_budget, tree)

    cert = TypeConfCert(
        cert_id=f"cert:{report.server_name}:{report.tool_name}",
        tool_name=report.tool_name,
        boundary_spec=spec,
        cap_budget=effective_budget,
        effect_tree=tree,
        sample_path=(0,),
        summary_cap=chk.summary,
        lock_ok=chk.lock_ok,
        cap_ok=chk.cap_ok,
    ).with_digest()

    return BoundaryGuardWrapper(
        tool_name=report.tool_name,
        server_name=report.server_name,
        boundary_spec=spec,
        allowed_fields=dict(props),
        required_fields=required,
        strict_closed_schema=True,
        cap_budget=effective_budget,
        lock_grade=op_lock,
        effect_tree=tree,
        cert=cert,
        audit_report=report,
    )


def audit_mcp_directory_readonly(
    mcp_dir: Path | str,
) -> tuple[list[SchemaAuditReport], list[BoundaryGuardWrapper]]:
    """Strictly read-only recursive audit + wrapper synthesis for all MCP *.json schemas."""
    root = Path(mcp_dir)
    if not root.exists():
        raise FileNotFoundError(f"MCP schema directory does not exist: {root}")
    json_files = sorted(root.rglob("*.json"))
    reports: list[SchemaAuditReport] = []
    wrappers: list[BoundaryGuardWrapper] = []
    for jf in json_files:
        raw, rep = audit_mcp_schema_file(jf, root_dir=root)
        wrapper = synthesize_boundary_guard_from_dict(
            raw,
            server_name=rep.server_name,
            source_relpath=rep.source_relpath,
        )
        reports.append(rep)
        wrappers.append(wrapper)
    return reports, wrappers


def _check_single_value_type(value: Any, spec: dict[str, Any], field_path: str) -> str | None:
    """Strict zero-coercion runtime JSON type checker (blocks bool-as-int & str-as-int)."""
    if "anyOf" in spec and isinstance(spec["anyOf"], list):
        for branch in spec["anyOf"]:
            if (
                isinstance(branch, dict)
                and _check_single_value_type(value, branch, field_path) is None
            ):
                return None
        return f"Field '{field_path}' failed all strict anyOf branches (got {type(value).__name__})"

    if "oneOf" in spec and isinstance(spec["oneOf"], list):
        matches = sum(
            1
            for branch in spec["oneOf"]
            if isinstance(branch, dict)
            and _check_single_value_type(value, branch, field_path) is None
        )
        if matches == 1:
            return None
        return f"Field '{field_path}' matched {matches} oneOf branches (expected exactly 1)"

    if "enum" in spec and isinstance(spec["enum"], list):
        # Strict identity-safe enum match (True != 1, False != 0)
        if not any(type(value) is type(opt) and value == opt for opt in spec["enum"]):
            return f"Field '{field_path}' value {value!r} not in strict enum {spec['enum']!r}"

    ptype = spec.get("type")
    if isinstance(ptype, list):
        for sub_t in ptype:
            sub_spec = dict(spec)
            sub_spec["type"] = sub_t
            if _check_single_value_type(value, sub_spec, field_path) is None:
                return None
        return f"Field '{field_path}' type {type(value).__name__} not in allowed {ptype!r}"

    if ptype == "boolean":
        if type(value) is not bool:
            return f"Field '{field_path}' expected strict boolean, got {type(value).__name__}"
        return None

    if ptype == "integer":
        # CRITICAL (ATK-09): Python bool is a subclass of int; reject bool strictly!
        if type(value) is not int:
            return f"Field '{field_path}' expected strict integer, got {type(value).__name__}"
        if "minimum" in spec and value < spec["minimum"]:
            return f"Field '{field_path}' value {value} < minimum {spec['minimum']}"
        if "maximum" in spec and value > spec["maximum"]:
            return f"Field '{field_path}' value {value} > maximum {spec['maximum']}"
        return None

    if ptype == "number":
        if type(value) not in (int, float):
            return f"Field '{field_path}' expected strict number, got {type(value).__name__}"
        if isinstance(value, float) and (value != value or value in (float("inf"), float("-inf"))):
            return f"Field '{field_path}' non-finite float rejected fail-closed"
        if "minimum" in spec and value < spec["minimum"]:
            return f"Field '{field_path}' value {value} < minimum {spec['minimum']}"
        if "maximum" in spec and value > spec["maximum"]:
            return f"Field '{field_path}' value {value} > maximum {spec['maximum']}"
        return None

    if ptype == "string":
        if type(value) is not str:
            return f"Field '{field_path}' expected strict string, got {type(value).__name__}"
        if "minLength" in spec and len(value) < int(spec["minLength"]):
            return f"Field '{field_path}' shorter than minLength"
        if "maxLength" in spec and len(value) > int(spec["maxLength"]):
            return f"Field '{field_path}' exceeds maxLength"
        return None

    if ptype == "array":
        if type(value) is not list:
            return f"Field '{field_path}' expected strict array, got {type(value).__name__}"
        if "minItems" in spec and len(value) < int(spec["minItems"]):
            return f"Field '{field_path}' has fewer items than minItems"
        if "maxItems" in spec and len(value) > int(spec["maxItems"]):
            return f"Field '{field_path}' exceeds maxItems"
        items_spec = spec.get("items")
        if isinstance(items_spec, dict):
            for idx, elem in enumerate(value):
                err = _check_single_value_type(elem, items_spec, f"{field_path}[{idx}]")
                if err is not None:
                    return err
        return None

    if ptype == "object":
        if type(value) is not dict:
            return f"Field '{field_path}' expected strict object, got {type(value).__name__}"
        raw_sub_props = spec.get("properties")
        sub_props: dict[str, Any] = raw_sub_props if isinstance(raw_sub_props, dict) else {}
        raw_sub_req = spec.get("required")
        sub_req: list[Any] = raw_sub_req if isinstance(raw_sub_req, list) else []
        for req_k in sub_req:
            if req_k not in value:
                return f"Missing required nested field '{field_path}.{req_k}'"
        for k, v in value.items():
            if k not in sub_props:
                return f"Undeclared nested field '{field_path}.{k}' blocked by closed schema"
            prop_sub = sub_props[k]
            if isinstance(prop_sub, dict):
                err = _check_single_value_type(v, prop_sub, f"{field_path}.{k}")
                if err is not None:
                    return err
        return None

    if ptype == "null":
        if value is not None:
            return f"Field '{field_path}' expected null, got {type(value).__name__}"
        return None

    # Fail closed on completely untyped field unless explicitly constrained by enum
    if "enum" in spec:
        return None
    return f"Field '{field_path}' has no concrete type constraint (fail-closed)"


def validate_arguments_strict(
    wrapper: BoundaryGuardWrapper,
    arguments: Any,
) -> tuple[bool, str | None]:
    """Validate runtime JSON call arguments strictly fail-closed against a wrapper."""
    if type(arguments) is not dict:
        return False, f"Arguments root must be JSON object, got {type(arguments).__name__}"

    for req_key in sorted(wrapper.required_fields):
        if req_key not in arguments:
            return False, f"Missing required parameter '{req_key}'"

    for key, val in arguments.items():
        if wrapper.strict_closed_schema and key not in wrapper.allowed_fields:
            return (
                False,
                f"ATK-10: Undeclared field '{key}' rejected by fail-closed boundary wrapper",
            )
        field_spec = wrapper.allowed_fields.get(key)
        if isinstance(field_spec, dict):
            err = _check_single_value_type(val, field_spec, key)
            if err is not None:
                return False, f"ATK-09: {err}"

    return True, None


def audit_contract_abi(
    abi_entry: dict[str, Any],
    *,
    contract_name: str = "Contract",
) -> BoundaryGuardWrapper:
    """Convert a Solidity/EVM smart-contract ABI method into a certified BoundaryGuardWrapper."""
    fn_name = str(abi_entry.get("name", "unknown_fn"))
    state_mut = str(abi_entry.get("stateMutability", "nonpayable"))
    raw_inputs = abi_entry.get("inputs")
    inputs: list[Any] = raw_inputs if isinstance(raw_inputs, list) else []

    props: dict[str, Any] = {}
    req: list[str] = []
    for idx, inp in enumerate(inputs):
        if not isinstance(inp, dict):
            continue
        iname = str(inp.get("name") or f"arg{idx}")
        itype = str(inp.get("type", "bytes"))
        if itype.startswith(("uint", "int")):
            prop_entry: dict[str, Any] = {"type": "integer"}
            if itype.startswith("uint"):
                prop_entry["minimum"] = 0
            props[iname] = prop_entry
        elif itype == "bool":
            props[iname] = {"type": "boolean"}
        else:
            props[iname] = {"type": "string"}
        req.append(iname)

    cap_mask = CAP_READ
    cost = 1
    if state_mut in ("nonpayable", "payable"):
        cap_mask |= CAP_WRITE | CAP_STATE_MUTATE
        cost += 3
    if state_mut == "payable":
        cap_mask |= CAP_CALLBACK
        cost += 2

    synth_schema = {
        "name": fn_name,
        "description": f"Smart-contract {contract_name}.{fn_name} ({state_mut})",
        "parameters": {
            "type": "object",
            "additionalProperties": False,
            "properties": props,
            "required": req,
        },
    }
    return synthesize_boundary_guard_from_dict(
        synth_schema,
        server_name=contract_name,
        source_relpath=f"{contract_name}/{fn_name}.abi.json",
        forbid_reentrant=True,
        op_cap=CapGrade(cap_mask, cost),
        cap_budget=CapGrade(cap_mask, cost),
        lock_grade=LockGrade.span(1, 1),
    )
