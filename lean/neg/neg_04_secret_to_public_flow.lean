import TypeConfGuard

open TypeConfGuard

/-- NEG-04: Falsely claiming `(High, Trusted) ⊑ (Low, Trusted)` secret exfiltration is allowed.
MUST FAIL Lean 4.37.0 kernel elaboration with rc = 1. -/
theorem neg_04_secret_to_public_flow :
    flowLe ⟨.high, .trusted⟩ ⟨.low, .trusted⟩ :=
  ⟨trivial, trivial⟩
