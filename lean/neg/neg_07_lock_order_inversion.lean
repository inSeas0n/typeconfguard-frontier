import TypeConfGuard

open TypeConfGuard

/-- NEG-07 (BUG3): Falsely claiming lock-order inversion `[5,5] · [2,2]` composes legally.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_07_lock_order_inversion :
    LockGrade.seq? (.span 5 5) (.span 2 2) = some (.span 5 2) :=
  rfl
