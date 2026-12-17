"""Per-certificate Pure-Init Lean 4.37.0 proof emitter and kernel verifier.

Emits standalone Lean 4.37.0 proof files importing `TypeConfGuard` with zero
`sorry`, zero `native_decide`, zero `bv_decide`, and zero `Classical.choice`.
"""

from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

from typeconfguard.attacker_vm import verify_erasure_oracle
from typeconfguard.effect_checker import certify_effect_tree_ref, check_boundary
from typeconfguard.ir import (
    CapGrade,
    Conf,
    EffTree,
    LockGrade,
    RuntimePayload,
    SecLabel,
    Taint,
    TypeConfCert,
)


def _lean_conf(c: Conf) -> str:
    return ".low" if c == Conf.LOW else ".high"


def _lean_taint(t: Taint) -> str:
    return ".trusted" if t == Taint.TRUSTED else ".untrusted"


def _lean_sec_label(lbl: SecLabel) -> str:
    return f"⟨{_lean_conf(lbl.conf)}, {_lean_taint(lbl.taint)}⟩"


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_cap(g: CapGrade) -> str:
    return f"(CapGrade.mk64 {g.mask} {g.cost})"


def _lean_lock(lk: LockGrade) -> str:
    if lk.kind == "empty":
        return ".empty"
    return f"(.span {lk.lo} {lk.hi})"


def _lean_eff_tree(tree: EffTree, indent: int = 2) -> str:
    pad = " " * indent
    if tree.kind == "leaf":
        return f"{pad}.leaf {_lean_cap(tree.cap)} {_lean_lock(tree.lock)}"
    if not tree.children:
        return f"{pad}.node {tree.op_id} {_lean_cap(tree.cap)} {_lean_lock(tree.lock)} []"
    child_lines = ",\n".join(_lean_eff_tree(c, indent + 2) for c in tree.children)
    return (
        f"{pad}.node {tree.op_id} {_lean_cap(tree.cap)} {_lean_lock(tree.lock)} [\n"
        f"{child_lines}\n"
        f"{pad}]"
    )


def _safe_ident(name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not cleaned or cleaned[0].isdigit():
        cleaned = f"Cert_{cleaned}"
    return cleaned


def emit_lean_certificate(
    cert: TypeConfCert,
    *,
    payload: RuntimePayload | None = None,
    locked: bool = False,
    namespace: str | None = None,
) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate theorem file for `cert`."""
    ns = _safe_ident(namespace or f"TypeConfGuardCert_{cert.tool_name}")
    spec = cert.boundary_spec
    active_payload = payload or RuntimePayload(
        actual_tag=spec.expected_tag,
        payload_label=spec.sink_label,
        is_reentrant=False,
        payload_value=0,
    )
    b_ok = check_boundary(spec, locked, active_payload)
    chk = certify_effect_tree_ref(cert.cap_budget, cert.effect_tree)
    erasure = verify_erasure_oracle(cert.effect_tree, cert.cap_budget, cert.sample_path)
    overall_ok = b_ok and chk.cap_ok and chk.lock_ok and erasure.erasure_match

    path_str = "[" + ", ".join(str(i) for i in cert.sample_path) + "]"
    tree_str = _lean_eff_tree(cert.effect_tree, indent=2)

    lines: list[str] = [
        "import TypeConfGuard",
        "",
        "/-!",
        f"# Auto-generated TypeConfGuard Certificate: {cert.cert_id}",
        f"Tool: `{cert.tool_name}`",
        f"Canonical SHA-256: `{cert.sha256_digest}`",
        "Pure-Init constructive kernel certificate (zero admits, zero classical axioms).",
        "-/",
        "",
        "open TypeConfGuard",
        "",
        f"namespace {ns}",
        "",
        f'def certId : String := "{cert.cert_id}"',
        f'def certSha256 : String := "{cert.sha256_digest}"',
        "",
        "def certSpec : BoundarySpec :=",
        f"  ⟨{spec.expected_tag}, {_lean_sec_label(spec.sink_label)}, "
        f"{_lean_bool(spec.forbid_reentrant)}⟩",
        "",
        f"def certLocked : Bool := {_lean_bool(locked)}",
        "",
        "def certPayload : RuntimePayload :=",
        f"  ⟨{active_payload.actual_tag}, {_lean_sec_label(active_payload.payload_label)}, "
        f"{_lean_bool(active_payload.is_reentrant)}, {active_payload.payload_value}⟩",
        "",
        f"def certBudget : CapGrade := {_lean_cap(cert.cap_budget)}",
        "",
        "def certTree : EffTree :=",
        tree_str,
        "",
        f"def certPath : List Nat := {path_str}",
        "",
    ]

    if overall_ok:
        lines.extend(
            [
                "theorem cert_eval_ok :",
                "    (evalCertificate certSpec certLocked certPayload "
                "certBudget certTree certPath).overallOk = true := rfl",
                "",
                "theorem cert_sound :",
                "    BoundaryCheck certSpec certLocked certPayload ∧",
                "    certifyEffectTree certBudget certTree = true :=",
                "  evalCertificate_sound certSpec certLocked certPayload "
                "certBudget certTree certPath cert_eval_ok",
                "",
            ]
        )
    else:
        lines.extend(
            [
                "theorem cert_eval_rejected :",
                "    (evalCertificate certSpec certLocked certPayload "
                "certBudget certTree certPath).overallOk = false := rfl",
                "",
            ]
        )

    lines.append(f"end {ns}")
    lines.append("")
    return "\n".join(lines)


def default_lean_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "lean"


def verify_lean_certificate_source(
    lean_source: str,
    *,
    lean_dir: Path | str | None = None,
    timeout_sec: int = 60,
) -> tuple[bool, str]:
    """Kernel-verify emitted Lean 4.37.0 certificate source via `lake env lean --stdin`."""
    ldir = Path(lean_dir) if lean_dir is not None else default_lean_dir()
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"

    proc = subprocess.run(
        [
            "lake",
            "-d",
            str(ldir),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--stdin",
        ],
        input=lean_source,
        text=True,
        capture_output=True,
        encoding="utf-8",
        env=env,
        timeout=timeout_sec,
        check=False,
    )
    output = (proc.stdout or "") + (proc.stderr or "")
    return proc.returncode == 0, output.strip()
