"""Symbolic Z3 verification tests covering TC1-TC5 and BUG1a-BUG5."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_z3_symbolic_suite_passes_all_laws_and_bug_witnesses() -> None:
    script = REPO_ROOT / "proofs" / "symbolic" / "verify_typeconfguard_z3.py"
    spec = importlib.util.spec_from_file_location("verify_typeconfguard_z3", script)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)

    report = mod.run_all_z3_checks()
    assert report["all_passed"] is True
    assert report["laws_passed"] == 5
    assert report["bug_witnesses_passed"] == 6
    bug_ids = {b["bug"] for b in report["bug_witnesses"]}
    assert bug_ids == {"BUG1a", "BUG1b", "BUG2", "BUG3", "BUG4", "BUG5"}
