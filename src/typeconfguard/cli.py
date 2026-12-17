"""Command-line interface for TypeConfGuard v1.0.0."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from typeconfguard.lean_emitter import emit_lean_certificate, verify_lean_certificate_source
from typeconfguard.mcp_proxy import MCPFirewallProxy
from typeconfguard.shim import audit_mcp_directory, audit_mcp_schema, synthesize_boundary_guard
from typeconfguard.verify import verify_golden_vectors


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="typeconfguard",
        description="TypeConfGuard v1.0.0 — Proof-Carrying MCP & Smart-Contract Security Certifier",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_audit = sub.add_parser("audit", help="Strictly read-only MCP schema file or directory audit")
    p_audit.add_argument("target", type=Path, help="MCP JSON schema file or directory")

    p_synth = sub.add_parser("synthesize", help="Synthesize certified fail-closed boundary wrapper")
    p_synth.add_argument("schema", type=Path, help="MCP JSON schema file")
    p_synth.add_argument("--out", type=Path, default=None, help="Optional JSON output path")

    p_verify = sub.add_parser("verify", help="Run 4-way semantic-fidelity golden vector verifier")
    p_verify.add_argument("--golden", type=Path, default=None, help="Path to golden_vectors.json")
    p_verify.add_argument("--sha256", type=Path, default=None, help="Path to .sha256 sidecar")
    p_verify.add_argument("--strict", action="store_true", help="Exit non-zero on any failure")

    p_emit = sub.add_parser("emit-lean", help="Emit Pure-Init Lean 4.37.0 certificate theorem")
    p_emit.add_argument("schema", type=Path, help="MCP JSON schema file")
    p_emit.add_argument("--out", type=Path, default=None, help="Optional .lean output path")
    p_emit.add_argument("--check", action="store_true", help="Kernel-verify with Lean 4.37.0")

    p_proxy = sub.add_parser("proxy", help="Run zero-dep JSON-RPC 2.0 MCP firewall proxy on stdio")
    p_proxy.add_argument("--schema-dir", type=Path, required=True, help="Read-only MCP schema dir")

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    if args.command == "audit":
        target: Path = args.target
        if target.is_dir():
            reports, wrappers = audit_mcp_directory(target)
            payload = {
                "schema_count": len(reports),
                "wrappers_synthesized": len(wrappers),
                "total_findings": sum(len(r.findings) for r in reports),
                "open_schema_count": sum(1 for r in reports if not r.closed_schema),
                "reports": [r.to_dict() for r in reports],
            }
        else:
            rep = audit_mcp_schema(target)
            payload = rep.to_dict()
        print(json.dumps(payload, indent=2))
        return 0

    if args.command == "synthesize":
        wrapper = synthesize_boundary_guard(args.schema)
        out_json = json.dumps(wrapper.to_dict(), indent=2)
        if args.out is not None:
            args.out.write_text(out_json + "\n", encoding="utf-8")
        else:
            print(out_json)
        return 0

    if args.command == "verify":
        verdict = verify_golden_vectors(args.golden, args.sha256, strict=False)
        print(json.dumps(verdict, indent=2))
        if not verdict["passed"]:
            return 1
        return 0

    if args.command == "emit-lean":
        wrapper = synthesize_boundary_guard(args.schema)
        lean_src = emit_lean_certificate(wrapper.cert)
        if args.out is not None:
            args.out.write_text(lean_src, encoding="utf-8")
        else:
            print(lean_src)
        if args.check:
            ok, msg = verify_lean_certificate_source(lean_src)
            if not ok:
                print(f"Lean kernel verification failed:\n{msg}", file=sys.stderr)
                return 1
        return 0

    if args.command == "proxy":
        proxy = MCPFirewallProxy()
        proxy.register_mcp_directory(args.schema_dir)
        proxy.serve_stdio()
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
