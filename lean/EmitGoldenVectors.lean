import TypeConfGuard

/-!
# EmitGoldenVectors

Executable Pure-Init Lean 4.37.0 oracle emitting `artifacts/golden_vectors.json` and
`artifacts/golden_vectors.json.sha256` (using a self-contained Pure-Init FIPS 180-4
SHA-256 implementation) to anchor 4-way semantic-fidelity verification across:
  Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Python/Z3 <-> Attacker VM & Erasure Oracle.

Run sequentially via:
  lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
-/

open TypeConfGuard

namespace EmitGoldenVectors

/-! ## Pure-Init FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32 <<< 24
  let b1 := (bs.get! (off + 1)).toUInt32 <<< 16
  let b2 := (bs.get! (off + 2)).toUInt32 <<< 8
  let b3 := (bs.get! (off + 3)).toUInt32
  b0 ||| b1 ||| b2 ||| b3

private def padSha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  for i in [:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    out := out.push ((bitLen >>> shift) &&& 0xFF).toUInt8
  return out

private def hexDigit (n : UInt8) : Char :=
  let d := n.toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def u32ToHex (x : UInt32) : String := Id.run do
  let mut chars : List Char := []
  for i in [:8] do
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    let nib : UInt8 := ((x >>> shift) &&& 0xF).toUInt8
    chars := chars ++ [hexDigit nib]
  return String.ofList chars

def sha256Hex (s : String) : String := Id.run do
  let padded := padSha256 s.toUTF8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [:64] do
      let bigS1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + bigS1 + ch + sha256K[i]! + w[i]!
      let bigS0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := bigS0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ## Canonical JSON Serialization Helpers -/

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def jsonOptNatList : Option (List Nat) → String
  | none => "null"
  | some xs => jsonNatList xs

private def jsonCapGrade (g : CapGrade) : String :=
  "{\"mask\":" ++ toString g.mask.toNat ++ ",\"cost\":" ++ toString g.cost ++ "}"

private def jsonLockGrade : LockGrade → String
  | .empty => "{\"kind\":\"empty\",\"lo\":0,\"hi\":0}"
  | .span lo hi => "{\"kind\":\"span\",\"lo\":" ++ toString lo ++ ",\"hi\":" ++ toString hi ++ "}"

private partial def jsonEffTree : EffTree → String
  | .leaf r lr =>
    "{\"kind\":\"leaf\",\"cap\":" ++ jsonCapGrade r ++ ",\"lock\":" ++ jsonLockGrade lr ++ "}"
  | .node opId opG opL children =>
    let cs := String.intercalate "," (children.map jsonEffTree)
    "{\"kind\":\"node\",\"op_id\":" ++ toString opId ++
    ",\"cap\":" ++ jsonCapGrade opG ++
    ",\"lock\":" ++ jsonLockGrade opL ++
    ",\"children\":[" ++ cs ++ "]}"

/-! ## Golden Vector Suite (28 Vectors Across TC1-TC5 and BUG1a-BUG5) -/

structure GoldenCase where
  id : String
  category : String
  description : String
  spec : BoundarySpec
  locked : Bool
  payload : RuntimePayload
  capBudget : CapGrade
  tree : EffTree
  samplePath : List Nat

private def simpleLeafTree (m c : Nat) (lk : LockGrade := .empty) : EffTree :=
  .leaf (CapGrade.mk64 m c) lk

private def twoStepTree (op1 m1 c1 : Nat) (l1 : LockGrade)
    (op2 m2 c2 : Nat) (l2 : LockGrade)
    (rm rc : Nat) (rl : LockGrade := .empty) : EffTree :=
  .node op1 (CapGrade.mk64 m1 c1) l1 [
    .node op2 (CapGrade.mk64 m2 c2) l2 [
      .leaf (CapGrade.mk64 rm rc) rl
    ]
  ]

private def goldenCases : List GoldenCase :=
  let hiMask : Nat := 9223372036854775809 -- (1 << 63) | 1
  let hiBudget : Nat := 9223372036854775815 -- (1 << 63) | 7
  [
    -- TC1: IFC Lattice Flow Soundness (4 vectors)
    { id := "GV-01", category := "TC1_IFC_ALLOW_BOT",
      description := "Low/Trusted payload flowing to Low/Trusted sink",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 10⟩,
      capBudget := CapGrade.mk64 0x01 2,
      tree := simpleLeafTree 0x01 1, samplePath := [] },

    { id := "GV-02", category := "TC1_IFC_ALLOW_SUBSUMPTION",
      description := "Low/Trusted payload flowing upward into High/Untrusted sink",
      spec := ⟨1, ⟨.high, .untrusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 11⟩,
      capBudget := CapGrade.mk64 0x03 4,
      tree := simpleLeafTree 0x01 2, samplePath := [] },

    { id := "GV-03", category := "TC1_BUG4_UNTRUSTED_TO_TRUSTED",
      description := "BUG4: Low/Untrusted MCP payload blocked from Low/Trusted sink",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .untrusted⟩, false, 12⟩,
      capBudget := CapGrade.mk64 0x03 4,
      tree := simpleLeafTree 0x01 1, samplePath := [] },

    { id := "GV-04", category := "TC1_SECRET_LEAK_BLOCKED",
      description := "High/Trusted secret blocked from Low/Trusted public sink",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.high, .trusted⟩, false, 13⟩,
      capBudget := CapGrade.mk64 0x03 4,
      tree := simpleLeafTree 0x01 1, samplePath := [] },

    -- TC2: Real-Ideal Type-Confusion Emulation & Reentrancy (5 vectors)
    { id := "GV-05", category := "TC2_LOCKED_NONREENTRANT_ALLOW",
      description := "Well-typed non-reentrant call admitted when locked=true",
      spec := ⟨7, ⟨.low, .trusted⟩, true⟩, locked := true,
      payload := ⟨7, ⟨.low, .trusted⟩, false, 77⟩,
      capBudget := CapGrade.mk64 0x07 5,
      tree := .node 10 (CapGrade.mk64 0x01 2) .empty [.leaf (CapGrade.mk64 0x02 2) .empty],
      samplePath := [0] },

    { id := "GV-06", category := "TC2_BUG1A_SPOOFED_TAG",
      description := "BUG1a: Confused deputy spoofed tag ty_act=2 != ty_exp=1 traps fail-closed",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨2, ⟨.low, .trusted⟩, false, 42⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := simpleLeafTree 0x01 1, samplePath := [] },

    { id := "GV-07", category := "TC2_BUG1B_REENTRANT_LOCKED",
      description := "BUG1b: Reentrant callback while locked=true traps fail-closed",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := true,
      payload := ⟨1, ⟨.low, .trusted⟩, true, 99⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := simpleLeafTree 0x01 1, samplePath := [] },

    { id := "GV-08", category := "TC2_REENTRANT_UNLOCKED_ALLOW",
      description := "Reentrant flag permitted when critical section is unlocked",
      spec := ⟨5, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨5, ⟨.low, .trusted⟩, true, 55⟩,
      capBudget := CapGrade.mk64 0x03 3,
      tree := simpleLeafTree 0x01 1, samplePath := [] },

    { id := "GV-09", category := "TC2_REENTRANT_POLICY_OPT_IN",
      description := "Reentrant callback permitted when forbidReentrant=false",
      spec := ⟨5, ⟨.high, .trusted⟩, false⟩, locked := true,
      payload := ⟨5, ⟨.high, .trusted⟩, true, 56⟩,
      capBudget := CapGrade.mk64 0x03 3,
      tree := simpleLeafTree 0x02 2, samplePath := [] },

    -- TC3a: CapGrade POM Laws & 64-bit Mask Parity (6 vectors)
    { id := "GV-10", category := "TC3A_CAP_EXACT_BOUNDARY",
      description := "Composed chain saturates exact capability mask and cost budget",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 20⟩,
      capBudget := CapGrade.mk64 0x03 6,
      tree := twoStepTree 1 0x01 2 .empty 2 0x02 3 .empty 0x01 1,
      samplePath := [0, 0] },

    { id := "GV-11", category := "TC3A_BUG2_CAP_MASK_ESCALATION",
      description := "BUG2: Composed READ(0x01,3) · EXEC(0x04,5) breaches READ|WRITE(0x03,6)",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 21⟩,
      capBudget := CapGrade.mk64 0x03 6,
      tree := twoStepTree 1 0x01 3 .empty 2 0x04 5 .empty 0x00 0,
      samplePath := [0, 0] },

    { id := "GV-12", category := "TC3A_CAP_MASK_ONLY_ESCALATION",
      description := "Capability bit 0x04 breaches 0x03 even when cumulative cost fits",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 22⟩,
      capBudget := CapGrade.mk64 0x03 100,
      tree := twoStepTree 1 0x01 1 .empty 2 0x04 1 .empty 0x00 0,
      samplePath := [0, 0] },

    { id := "GV-13", category := "TC3A_COST_ONLY_OVERFLOW",
      description := "Cumulative cost 4 + 5 = 9 exceeds budget 8 even when mask matches",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 23⟩,
      capBudget := CapGrade.mk64 0x01 8,
      tree := twoStepTree 1 0x01 4 .empty 2 0x01 5 .empty 0x00 0,
      samplePath := [0, 0] },

    { id := "GV-14", category := "TC3A_HIGHBIT_64_ALLOW",
      description := "Full 64-bit capability mask bit-63 subset check passes",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 24⟩,
      capBudget := CapGrade.mk64 hiBudget 10,
      tree := twoStepTree 1 hiMask 3 .empty 2 0x02 4 .empty 0x04 2,
      samplePath := [0, 0] },

    { id := "GV-15", category := "TC3A_HIGHBIT_64_BLOCK",
      description := "Full 64-bit capability mask bit-63 rejected by low-bit budget",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 25⟩,
      capBudget := CapGrade.mk64 0x0F 10,
      tree := twoStepTree 1 hiMask 1 .empty 2 0x02 1 .empty 0x00 0,
      samplePath := [0, 0] },

    -- TC3b: LockGrade Strict Ascending Deadlock Freedom (5 vectors)
    { id := "GV-16", category := "TC3B_LOCK_ASCENDING_3STEP",
      description := "Strictly ascending lock intervals [1,2] -> [3,4] -> residual [5,6] pass",
      spec := ⟨2, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨2, ⟨.low, .trusted⟩, false, 30⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := twoStepTree 11 0x01 2 (.span 1 2) 12 0x02 3 (.span 3 4) 0x04 2 (.span 5 6),
      samplePath := [0, 0] },

    { id := "GV-17", category := "TC3B_BUG3_LOCK_INVERSION",
      description := "BUG3: Lock inversion [5,5] -> [2,2] rejected fail-closed",
      spec := ⟨2, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨2, ⟨.low, .trusted⟩, false, 31⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := twoStepTree 11 0x01 1 (.span 5 5) 12 0x02 1 (.span 2 2) 0x00 0 .empty,
      samplePath := [0, 0] },

    { id := "GV-18", category := "TC3B_LOCK_CYCLE_3",
      description := "Three-lock cycle [1,2] -> [3,4] -> residual [0,0] rejected",
      spec := ⟨2, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨2, ⟨.low, .trusted⟩, false, 32⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := twoStepTree 11 0x01 1 (.span 1 2) 12 0x02 1 (.span 3 4) 0x00 0 (.span 0 0),
      samplePath := [0, 0] },

    { id := "GV-19", category := "TC3B_LOCK_EQUAL_SELF_REACQUIRE",
      description := "Equal lock reacquisition [2,2] -> [2,2] violates strict < order",
      spec := ⟨2, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨2, ⟨.low, .trusted⟩, false, 33⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := twoStepTree 11 0x01 1 (.span 2 2) 12 0x02 1 (.span 2 2) 0x00 0 .empty,
      samplePath := [0, 0] },

    { id := "GV-20", category := "TC3B_LOCK_MALFORMED_INTERVAL",
      description := "Malformed lock span [4,2] with lo > hi rejected",
      spec := ⟨2, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨2, ⟨.low, .trusted⟩, false, 34⟩,
      capBudget := CapGrade.mk64 0x07 10,
      tree := simpleLeafTree 0x01 1 (.span 4 2), samplePath := [] },

    -- TC4 & TC5: Flexibly Graded Effect Trees, Residual Leaves & Compositional Gate (8 vectors)
    { id := "GV-21", category := "TC4_TC5_WITNESS_BRANCH0",
      description := "Inhabitation witness 3-step tree branch 0 with residual leaf and ascending locks",
      spec := witnessSpec, locked := witnessHostState.locked,
      payload := witnessPayload,
      capBudget := witnessBudget,
      tree := witnessTree3Step, samplePath := [0, 0, 0] },

    { id := "GV-22", category := "TC4_TC5_WITNESS_BRANCH1",
      description := "Inhabitation witness 3-step tree branch 1 verifying erasure commutation",
      spec := witnessSpec, locked := witnessHostState.locked,
      payload := witnessPayload,
      capBudget := witnessBudget,
      tree := witnessTree3Step, samplePath := [1, 0] },

    { id := "GV-23", category := "TC4_BUG5_RESIDUAL_MASK_ESCALATION",
      description := "BUG5: Hidden residual leaf EXEC(0x08) caught against READ(0x01) budget",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 40⟩,
      capBudget := CapGrade.mk64 0x01 5,
      tree := .node 10 (CapGrade.mk64 0x01 1) .empty [.leaf (CapGrade.mk64 0x08 2) .empty],
      samplePath := [0] },

    { id := "GV-24", category := "TC4_BUG5_RESIDUAL_COST_OVERFLOW",
      description := "BUG5 cost variant: residual leaf cost 5 pushes total 2 + 5 = 7 over budget 6",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 41⟩,
      capBudget := CapGrade.mk64 0x03 6,
      tree := .node 10 (CapGrade.mk64 0x01 2) .empty [.leaf (CapGrade.mk64 0x02 5) .empty],
      samplePath := [0] },

    { id := "GV-25", category := "TC4_RESIDUAL_LOCK_INVERSION",
      description := "Residual continuation lock [2,3] collides with already held [1,2]",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 42⟩,
      capBudget := CapGrade.mk64 0x03 6,
      tree := .node 10 (CapGrade.mk64 0x01 1) (.span 1 2) [.leaf (CapGrade.mk64 0x02 1) (.span 2 3)],
      samplePath := [0] },

    { id := "GV-26", category := "TC4_UNCERTIFIED_SIBLING_BRANCH",
      description := "Untaken sibling branch carrying 0xFF fails static tree summary certification",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨1, ⟨.low, .trusted⟩, false, 43⟩,
      capBudget := CapGrade.mk64 0x03 10,
      tree := .node 20 (CapGrade.mk64 0x01 1) .empty [
        .leaf (CapGrade.mk64 0x02 1) .empty,
        .node 21 (CapGrade.mk64 0xFF 1) .empty [.leaf CapGrade.one .empty]
      ],
      samplePath := [0] },

    { id := "GV-27", category := "TC5_SMART_CONTRACT_VAULT_ALLOW",
      description := "Certified smart-contract vault withdrawal tree with lock ordering and IFC guard",
      spec := ⟨42, ⟨.low, .trusted⟩, true⟩, locked := false,
      payload := ⟨42, ⟨.low, .trusted⟩, false, 500⟩,
      capBudget := CapGrade.mk64 0x1F 12,
      tree := .node 201 (CapGrade.mk64 0x01 2) (.span 1 1) [
        .node 202 (CapGrade.mk64 0x04 3) (.span 2 2) [
          .leaf (CapGrade.mk64 0x10 4) (.span 3 4)
        ],
        .node 203 (CapGrade.mk64 0x02 2) (.span 2 3) [
          .leaf (CapGrade.mk64 0x08 5) (.span 5 5)
        ]
      ],
      samplePath := [0, 0] },

    { id := "GV-28", category := "TC5_COMPOSITIONAL_DUAL_FAIL",
      description := "Simultaneous spoofed tag + untrusted taint + cap escalation + lock inversion",
      spec := ⟨1, ⟨.low, .trusted⟩, true⟩, locked := true,
      payload := ⟨9, ⟨.high, .untrusted⟩, true, 999⟩,
      capBudget := CapGrade.mk64 0x01 2,
      tree := twoStepTree 301 0x01 2 (.span 8 9) 302 0x10 5 (.span 1 2) 0x20 3 (.span 0 0),
      samplePath := [0, 0] }
  ]

private def serializeCase (gc : GoldenCase) : String :=
  let ifcOk := flowLeBool gc.payload.payloadLabel gc.spec.sinkLabel
  let verdict := evalCertificate gc.spec gc.locked gc.payload gc.capBudget gc.tree gc.samplePath
  let erasedOps := runUngradedTrace (eraseGrades gc.tree) gc.samplePath
  let boundaryJson :=
    "{" ++
    "\"expected_tag\":" ++ toString gc.spec.expectedTag ++ "," ++
    "\"sink_conf\":" ++ toString gc.spec.sinkLabel.conf.toNat ++ "," ++
    "\"sink_taint\":" ++ toString gc.spec.sinkLabel.taint.toNat ++ "," ++
    "\"forbid_reentrant\":" ++ jsonBool gc.spec.forbidReentrant ++ "," ++
    "\"locked\":" ++ jsonBool gc.locked ++ "," ++
    "\"actual_tag\":" ++ toString gc.payload.actualTag ++ "," ++
    "\"payload_conf\":" ++ toString gc.payload.payloadLabel.conf.toNat ++ "," ++
    "\"payload_taint\":" ++ toString gc.payload.payloadLabel.taint.toNat ++ "," ++
    "\"is_reentrant\":" ++ jsonBool gc.payload.isReentrant ++ "," ++
    "\"payload_value\":" ++ toString gc.payload.payloadValue ++
    "}"
  let expectedJson :=
    "{" ++
    "\"ifc_flow_ok\":" ++ jsonBool ifcOk ++ "," ++
    "\"boundary_ok\":" ++ jsonBool verdict.boundaryOk ++ "," ++
    "\"cap_ok\":" ++ jsonBool verdict.capOk ++ "," ++
    "\"lock_ok\":" ++ jsonBool verdict.lockOk ++ "," ++
    "\"tree_cap_mask\":" ++ toString verdict.treeCapMask ++ "," ++
    "\"tree_cap_cost\":" ++ toString verdict.treeCapCost ++ "," ++
    "\"erasure_match\":" ++ jsonBool verdict.erasureMatch ++ "," ++
    "\"erased_ops\":" ++ jsonOptNatList erasedOps ++ "," ++
    "\"overall_ok\":" ++ jsonBool verdict.overallOk ++
    "}"
  "{" ++
  "\"id\":" ++ jsonStr gc.id ++ "," ++
  "\"category\":" ++ jsonStr gc.category ++ "," ++
  "\"description\":" ++ jsonStr gc.description ++ "," ++
  "\"boundary\":" ++ boundaryJson ++ "," ++
  "\"cap_budget\":" ++ jsonCapGrade gc.capBudget ++ "," ++
  "\"tree\":" ++ jsonEffTree gc.tree ++ "," ++
  "\"sample_path\":" ++ jsonNatList gc.samplePath ++ "," ++
  "\"expected\":" ++ expectedJson ++
  "}"

def buildGoldenJson : String :=
  let items := String.intercalate ",\n    " (goldenCases.map serializeCase)
  "{\n" ++
  "  \"schema_version\": \"typeconfguard.golden.v1\",\n" ++
  "  \"lean_version\": \"4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString goldenCases.length ++ ",\n" ++
  "  \"vectors\": [\n    " ++ items ++ "\n  ]\n}\n"

end EmitGoldenVectors

def main : IO Unit := do
  -- Self-test Pure-Init SHA-256 against FIPS 180-4 test vector "abc"
  let abcHash := EmitGoldenVectors.sha256Hex "abc"
  if abcHash != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    throw (IO.userError s!"SHA-256 self-test failed: {abcHash}")
  let jsonText := EmitGoldenVectors.buildGoldenJson
  let digest := EmitGoldenVectors.sha256Hex jsonText
  let cwd ← IO.currentDir
  let outDir : System.FilePath :=
    if cwd.fileName == some "lean" then cwd.parent.getD cwd / "artifacts"
    else cwd / "artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.json.sha256"
  IO.FS.writeFile jsonPath jsonText
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"Emitted {jsonPath} ({jsonText.length} chars, sha256={digest})"
