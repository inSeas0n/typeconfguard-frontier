import TypeConfGuard

open TypeConfGuard

/-- NEG-01 (BUG1a): Falsely claiming spoofed tag `ty_act = 2` passes `ty_exp = 1` boundary guard.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_01_spoofed_type_passes_guard :
    boundaryCheckBool ⟨1, SecLabel.bot, true⟩ false ⟨2, SecLabel.bot, false, 42⟩ = true :=
  rfl
