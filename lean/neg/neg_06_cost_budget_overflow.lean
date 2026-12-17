import TypeConfGuard

open TypeConfGuard

/-- NEG-06: Falsely claiming cumulative cost `4 + 5 ≤ 8` passes `CapGrade.leBool`.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_06_cost_budget_overflow :
    CapGrade.leBool
      (CapGrade.mul (CapGrade.mk64 0x01 4) (CapGrade.mk64 0x01 5))
      (CapGrade.mk64 0x01 8) = true :=
  rfl
