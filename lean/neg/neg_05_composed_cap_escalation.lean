import TypeConfGuard

open TypeConfGuard

/-- NEG-05 (BUG2): Falsely claiming composed `0x01(3) · 0x04(5) ≤ 0x03(6)` passes `CapGrade.leBool`.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_05_composed_cap_escalation :
    CapGrade.leBool
      (CapGrade.mul (CapGrade.mk64 0x01 3) (CapGrade.mk64 0x04 5))
      (CapGrade.mk64 0x03 6) = true :=
  rfl
