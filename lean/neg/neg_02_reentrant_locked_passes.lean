import TypeConfGuard

open TypeConfGuard

/-- NEG-02 (BUG1b): Falsely claiming a reentrant callback passes while `locked = true`.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_02_reentrant_locked_passes :
    boundaryCheckBool ⟨1, SecLabel.bot, true⟩ true ⟨1, SecLabel.bot, true, 99⟩ = true :=
  rfl
