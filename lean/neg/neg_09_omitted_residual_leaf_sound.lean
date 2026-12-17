import TypeConfGuard

open TypeConfGuard

/-- NEG-09 (BUG5): Falsely claiming a tree with residual leaf `0x08` passes budget `0x01`.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_09_omitted_residual_leaf_sound :
    certifyEffectTree (CapGrade.mk64 0x01 5)
      (.node 10 (CapGrade.mk64 0x01 1) .empty [.leaf (CapGrade.mk64 0x08 2) .empty]) = true :=
  rfl
