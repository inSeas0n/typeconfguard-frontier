import TypeConfGuard

open TypeConfGuard

/-- NEG-03 (BUG4): Falsely claiming `(Low, Untrusted) ⊑ (Low, Trusted)`.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_03_untrusted_to_trusted_flow :
    flowLe ⟨.low, .untrusted⟩ ⟨.low, .trusted⟩ :=
  ⟨trivial, trivial⟩
