"""Sequential Lean 4.37.0 formal proof, axiom audit, negative control, and cert emission tests."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

from typeconfguard import (
    CAP_READ,
    CapGrade,
    Conf,
    SecLabel,
    Taint,
    emit_lean_certificate,
    synthesize_boundary_guard,
    verify_lean_certificate_source,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_verify_axioms_zero_forbidden() -> None:
    proc = subprocess.run(
        [
            "lake",
            "-d",
            str(LEAN_DIR),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            str(LEAN_DIR / "VerifyAxioms.lean"),
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=_lean_env(),
        timeout=120,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    out = proc.stdout + proc.stderr
    for forbidden in ("sorryAx", "Lean.ofReduceBool", "Classical.choice", "Quot.sound"):
        assert forbidden not in out, f"Forbidden axiom {forbidden} appeared in VerifyAxioms output"
    theorem_lines = [ln for ln in out.splitlines() if ln.startswith("'TypeConfGuard.")]
    assert len(theorem_lines) >= 75, f"Expected >=75 audited theorems, got {len(theorem_lines)}"


def test_lean_all_10_negative_controls_fail_kernel_elaboration() -> None:
    neg_dir = LEAN_DIR / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, got {len(neg_files)}"

    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "-d",
                str(LEAN_DIR),
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            env=_lean_env(),
            timeout=90,
            check=False,
        )
        assert proc.returncode != 0, f"Negative control {nf.name} unexpectedly passed Lean kernel!"


def test_emitted_lean_certificate_kernel_verifies() -> None:
    schema = {
        "name": "ledger_read",
        "description": "Read immutable ledger balance",
        "parameters": {
            "type": "object",
            "additionalProperties": False,
            "properties": {"account": {"type": "string", "minLength": 1}},
            "required": ["account"],
        },
    }
    wrapper = synthesize_boundary_guard(
        schema,
        server_name="ledger",
        sink_label=SecLabel(Conf.LOW, Taint.TRUSTED),
        cap_budget=CapGrade(CAP_READ, 4),
    )
    lean_src = emit_lean_certificate(wrapper.cert)
    assert "sorry" not in lean_src
    assert "native_decide" not in lean_src
    ok, msg = verify_lean_certificate_source(lean_src, lean_dir=LEAN_DIR)
    assert ok, msg
