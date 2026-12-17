import TypeConfGuard

open TypeConfGuard

/-- NEG-08: Falsely claiming 3-lock cycle `[1,2] · [3,4] · [0,0]` is cycle-free (`some`).
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_08_lock_cycle_allowed :
    (match LockGrade.seq? (.span 1 2) (.span 3 4) with
     | some c => LockGrade.seq? c (.span 0 0)
     | none => none) = some (.span 1 0) :=
  rfl
