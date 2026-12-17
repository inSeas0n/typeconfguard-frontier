import TypeConfGuard

open TypeConfGuard

/-- NEG-10: Falsely claiming an uncertified branch grade `0xFF` is bounded by `0x03` after erasure.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_10_erasure_bypass_unbounded :
    certifyEffectTree (CapGrade.mk64 0x03 10)
      (.node 20 (CapGrade.mk64 0x01 1) .empty
        [.leaf (CapGrade.mk64 0x02 1) .empty,
         .node 21 (CapGrade.mk64 0xFF 1) .empty [.leaf CapGrade.one .empty]]) = true :=
  rfl
