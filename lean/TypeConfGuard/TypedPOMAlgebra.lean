import TypeConfGuard.IFCLatticeCore

/-!
# TypeConfGuard.TypedPOMAlgebra

Constructive Pure-Init Lean 4.37.0 formalization of Typed Partially-Ordered Monoids (POMs)
for computational effects (`arXiv:2612.04709`):
- `Mask64`: Exact 64-bit unsigned capability bitmask (isomorphic to `uint64_t` / `UInt64`,
  represented constructively via `Nat` bit-level recursion so all proofs use ZERO axioms
  and ZERO `Classical.choice`).
- `CapGrade` (`Mask64` capability bitmask × `Nat` cumulative cost) POM laws & monotonicity (TC3a).
- `LockGrade` (strict ascending lock-order interval `[lo, hi]`) typed POM laws &
  deadlock-freedom acyclicity (TC3b).
- Refutations of BUG3 (lock-order inversion `[5,5] · [2,2]`) and 3-lock cycles.
-/

namespace TypeConfGuard

/-! ## 1. Pure Constructive `Nat` Order & Exact 64-bit Bitmask Helpers (0 Axioms) -/

/-- Kernel-GMP-accelerated constructive `Nat` `≤` boolean check (0 axioms). -/
abbrev natLeBool (m n : Nat) : Bool := Nat.ble m n

theorem natLeBool_eq_true_iff : ∀ m n : Nat, natLeBool m n = true ↔ m ≤ n
  | 0, n => ⟨fun _ => Nat.zero_le n, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | m + 1, n + 1 =>
    let ih := natLeBool_eq_true_iff m n
    ⟨fun h => Nat.succ_le_succ (ih.mp h),
     fun h => ih.mpr (Nat.le_of_succ_le_succ h)⟩

/-- Constructive `k`-bit bitvector type `Bits k`, exact 64-bit width at `k = 64`. -/
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons : Bool → Bits n → Bits (n + 1)
deriving DecidableEq, Repr, BEq

namespace Bits

def zero : (k : Nat) → Bits k
  | 0 => .nil
  | k + 1 => .cons false (zero k)

def or : {k : Nat} → Bits k → Bits k → Bits k
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a as, .cons b bs => .cons (a || b) (or as bs)

def andNot : {k : Nat} → Bits k → Bits k → Bits k
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a as, .cons b bs => .cons (a && !b) (andNot as bs)

def isZero : {k : Nat} → Bits k → Bool
  | 0, .nil => true
  | _ + 1, .cons b bs => !b && isZero bs

def subBool : {k : Nat} → Bits k → Bits k → Bool
  | 0, .nil, .nil => true
  | _ + 1, .cons a as, .cons b bs => (!a || b) && subBool as bs

def ofNat : (k : Nat) → Nat → Bits k
  | 0, _ => .nil
  | k + 1, n => .cons (match n % 2 with | 0 => false | _ => true) (ofNat k (n / 2))

def toNat : {k : Nat} → Bits k → Nat
  | 0, .nil => 0
  | _ + 1, .cons false bs => 2 * toNat bs
  | _ + 1, .cons true bs => 1 + 2 * toNat bs

theorem isZero_eq_true_iff : ∀ {k : Nat} (x : Bits k), isZero x = true ↔ x = zero k
  | 0, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, .cons false xs =>
    let ih := isZero_eq_true_iff xs
    ⟨fun h => congrArg (Bits.cons false) (ih.mp h),
     fun h => by cases h; exact ih.mpr rfl⟩
  | _ + 1, .cons true _ =>
    ⟨fun h => (by cases h), fun h => (by cases h)⟩

def tail : {k : Nat} → Bits (k + 1) → Bits k
  | _, .cons _ bs => bs

def head : {k : Nat} → Bits (k + 1) → Bool
  | _, .cons b _ => b

theorem andNot_eq_zero_iff_subBool : ∀ {k : Nat} (a b : Bits k),
    andNot a b = zero k ↔ subBool a b = true
  | 0, .nil, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, .cons a as, .cons b bs => by
    have ih := andNot_eq_zero_iff_subBool as bs
    cases a <;> cases b
    · constructor
      · intro h; exact ih.mp (congrArg tail h)
      · intro h; exact congrArg (Bits.cons false) (ih.mpr h)
    · constructor
      · intro h; exact ih.mp (congrArg tail h)
      · intro h; exact congrArg (Bits.cons false) (ih.mpr h)
    · constructor
      · intro h; have hh := congrArg head h; cases hh
      · intro h; cases h
    · constructor
      · intro h; exact ih.mp (congrArg tail h)
      · intro h; exact congrArg (Bits.cons false) (ih.mpr h)

theorem subBool_refl : ∀ {k : Nat} (a : Bits k), subBool a a = true
  | 0, .nil => rfl
  | _ + 1, .cons false as => subBool_refl as
  | _ + 1, .cons true as => subBool_refl as

theorem subBool_antisymm : ∀ {k : Nat} {a b : Bits k},
    subBool a b = true → subBool b a = true → a = b
  | 0, .nil, .nil, _, _ => rfl
  | _ + 1, .cons false as, .cons false bs, h1, h2 =>
    congrArg (Bits.cons false) (subBool_antisymm h1 h2)
  | _ + 1, .cons true as, .cons true bs, h1, h2 =>
    congrArg (Bits.cons true) (subBool_antisymm h1 h2)
  | _ + 1, .cons false _, .cons true _, _, h2 => by cases h2
  | _ + 1, .cons true _, .cons false _, h1, _ => by cases h1

theorem subBool_trans : ∀ {k : Nat} {a b c : Bits k},
    subBool a b = true → subBool b c = true → subBool a c = true
  | 0, .nil, .nil, .nil, _, _ => rfl
  | _ + 1, .cons a as, .cons b bs, .cons c cs, h1, h2 => by
    cases a <;> cases b <;> cases c
    · exact @subBool_trans _ as bs cs h1 h2
    · exact @subBool_trans _ as bs cs h1 h2
    · cases h2
    · exact @subBool_trans _ as bs cs h1 h2
    · cases h1
    · cases h1
    · cases h2
    · exact @subBool_trans _ as bs cs h1 h2

theorem or_zero_left : ∀ {k : Nat} (a : Bits k), or (zero k) a = a
  | 0, .nil => rfl
  | _ + 1, .cons false as => congrArg (Bits.cons false) (or_zero_left as)
  | _ + 1, .cons true as => congrArg (Bits.cons true) (or_zero_left as)

theorem or_zero_right : ∀ {k : Nat} (a : Bits k), or a (zero k) = a
  | 0, .nil => rfl
  | _ + 1, .cons false as => congrArg (Bits.cons false) (or_zero_right as)
  | _ + 1, .cons true as => congrArg (Bits.cons true) (or_zero_right as)

theorem or_assoc : ∀ {k : Nat} (a b c : Bits k), or (or a b) c = or a (or b c)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs, .cons c cs => by
    cases a <;> cases b <;> cases c <;>
      exact congrArg (Bits.cons _) (or_assoc as bs cs)

theorem subBool_or_mono : ∀ {k : Nat} {a a' b b' : Bits k},
    subBool a a' = true → subBool b b' = true → subBool (or a b) (or a' b') = true
  | 0, .nil, .nil, .nil, .nil, _, _ => rfl
  | _ + 1, .cons a as, .cons a' as', .cons b bs, .cons b' bs', ha, hb => by
    cases a <;> cases a' <;> cases b <;> cases b'
    all_goals first
      | (cases ha)
      | (cases hb)
      | exact @subBool_or_mono _ as as' bs bs' ha hb

theorem subBool_or_left : ∀ {k : Nat} (a b : Bits k), subBool a (or a b) = true
  | 0, .nil, .nil => rfl
  | _ + 1, .cons false as, .cons _ bs => subBool_or_left as bs
  | _ + 1, .cons true as, .cons _ bs => subBool_or_left as bs

theorem subBool_or_right : ∀ {k : Nat} (a b : Bits k), subBool b (or a b) = true
  | 0, .nil, .nil => rfl
  | _ + 1, .cons _ as, .cons false bs => subBool_or_right as bs
  | _ + 1, .cons false as, .cons true bs => subBool_or_right as bs
  | _ + 1, .cons true as, .cons true bs => subBool_or_right as bs

theorem subBool_or_lub : ∀ {k : Nat} {a b c : Bits k},
    subBool a c = true → subBool b c = true → subBool (or a b) c = true
  | 0, .nil, .nil, .nil, _, _ => rfl
  | _ + 1, .cons a as, .cons b bs, .cons c cs, ha, hb => by
    cases a <;> cases b <;> cases c
    all_goals first
      | (cases ha)
      | (cases hb)
      | exact @subBool_or_lub _ as bs cs ha hb

end Bits

/-- Exact 64-bit unsigned capability bitmask (isomorphic to `uint64_t` / `UInt64`). -/
abbrev Mask64 := Bits 64

namespace Mask64

def zero : Mask64 := Bits.zero 64
def ofNat (n : Nat) : Mask64 := Bits.ofNat 64 n
def toNat (m : Mask64) : Nat := Bits.toNat m
def or (a b : Mask64) : Mask64 := Bits.or a b
def andNot (a b : Mask64) : Mask64 := Bits.andNot a b
def subBool (a b : Mask64) : Bool := Bits.subBool a b

end Mask64

/-! ## 2. Capability-Budget POM (`CapGrade`) -/

/-- Capability bitmask (`Mask64`, exact 64-bit) + cumulative cost grade (`Nat`). -/
structure CapGrade where
  mask : Mask64
  cost : Nat
deriving DecidableEq, Repr, BEq

namespace CapGrade

/-- Construct a `CapGrade` from a 64-bit capability bitmask integer and cost. -/
def mk64 (m : Nat) (c : Nat) : CapGrade := ⟨Mask64.ofNat m, c⟩

/-- Monoid unit `(0, 0)`. -/
def one : CapGrade := ⟨Mask64.zero, 0⟩

/-- Monoid sequential/parallel composition `(m1 | m2, c1 + c2)`. -/
def mul (a b : CapGrade) : CapGrade :=
  ⟨Mask64.or a.mask b.mask, a.cost + b.cost⟩

/-- Partial order `(m1, c1) ≤ (m2, c2) ↔ (m1 & ~m2 = 0) ∧ c1 ≤ c2`. -/
def le (a b : CapGrade) : Prop :=
  Mask64.andNot a.mask b.mask = Mask64.zero ∧ a.cost ≤ b.cost

/-- Executable decidable order check on `CapGrade`. -/
def leBool (a b : CapGrade) : Bool :=
  Mask64.subBool a.mask b.mask && natLeBool a.cost b.cost

theorem leBool_eq_true_iff (a b : CapGrade) : leBool a b = true ↔ le a b := by
  unfold leBool le
  constructor
  · intro h
    have h2 := (bool_and_eq_true_iff _ _).mp h
    exact ⟨(Bits.andNot_eq_zero_iff_subBool a.mask b.mask).mpr h2.1,
           (natLeBool_eq_true_iff a.cost b.cost).mp h2.2⟩
  · intro h
    exact (bool_and_eq_true_iff _ _).mpr
      ⟨(Bits.andNot_eq_zero_iff_subBool a.mask b.mask).mp h.1,
       (natLeBool_eq_true_iff a.cost b.cost).mpr h.2⟩

theorem le_refl (a : CapGrade) : le a a :=
  ⟨(Bits.andNot_eq_zero_iff_subBool a.mask a.mask).mpr (Bits.subBool_refl a.mask),
   Nat.le_refl a.cost⟩

theorem le_antisymm {a b : CapGrade} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a with
  | mk m1 c1 =>
    cases b with
    | mk m2 c2 =>
      have hm1 := (Bits.andNot_eq_zero_iff_subBool m1 m2).mp h1.1
      have hm2 := (Bits.andNot_eq_zero_iff_subBool m2 m1).mp h2.1
      have hm : m1 = m2 := Bits.subBool_antisymm hm1 hm2
      have hc : c1 = c2 := Nat.le_antisymm h1.2 h2.2
      rw [hm, hc]

theorem le_trans {a b c : CapGrade} (h1 : le a b) (h2 : le b c) : le a c :=
  ⟨(Bits.andNot_eq_zero_iff_subBool a.mask c.mask).mpr
     (Bits.subBool_trans
       ((Bits.andNot_eq_zero_iff_subBool a.mask b.mask).mp h1.1)
       ((Bits.andNot_eq_zero_iff_subBool b.mask c.mask).mp h2.1)),
   Nat.le_trans h1.2 h2.2⟩

theorem mul_one_left (a : CapGrade) : mul one a = a := by
  cases a with
  | mk m c =>
    unfold mul one Mask64.or Mask64.zero
    rw [Bits.or_zero_left m, Nat.zero_add]

theorem mul_one_right (a : CapGrade) : mul a one = a := by
  cases a with
  | mk m c =>
    unfold mul one Mask64.or Mask64.zero
    rw [Bits.or_zero_right m, Nat.add_zero]

theorem mul_assoc (a b c : CapGrade) : mul (mul a b) c = mul a (mul b c) := by
  cases a with
  | mk ma ca =>
    cases b with
    | mk mb cb =>
      cases c with
      | mk mc cc =>
        unfold mul Mask64.or
        rw [Bits.or_assoc ma mb mc, Nat.add_assoc]

/-- TC3a: Monotonicity of `CapGrade` composition under the partial order. -/
theorem mul_mono {a a' b b' : CapGrade} (ha : le a a') (hb : le b b') :
    le (mul a b) (mul a' b') :=
  ⟨(Bits.andNot_eq_zero_iff_subBool _ _).mpr
     (Bits.subBool_or_mono
       ((Bits.andNot_eq_zero_iff_subBool _ _).mp ha.1)
       ((Bits.andNot_eq_zero_iff_subBool _ _).mp hb.1)),
   Nat.add_le_add ha.2 hb.2⟩

theorem le_mul_left (a b : CapGrade) : le a (mul a b) :=
  ⟨(Bits.andNot_eq_zero_iff_subBool _ _).mpr (Bits.subBool_or_left a.mask b.mask),
   Nat.le_add_right a.cost b.cost⟩

theorem le_mul_right (a b : CapGrade) : le b (mul a b) :=
  ⟨(Bits.andNot_eq_zero_iff_subBool _ _).mpr (Bits.subBool_or_right a.mask b.mask),
   Nat.le_add_left b.cost a.cost⟩

/-- Constructive `Nat` max (0 axioms). -/
def natMax (a b : Nat) : Nat :=
  match natLeBool a b with
  | true => b
  | false => a

private theorem nat_le_or_gt : ∀ a b : Nat, natLeBool a b = false → b ≤ a
  | 0, _, h => by cases h
  | _ + 1, 0, _ => Nat.zero_le _
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_le_or_gt a b h)

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : natLeBool a b with
  | true => exact (natLeBool_eq_true_iff a b).mp h
  | false => exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : natLeBool a b with
  | true => exact Nat.le_refl b
  | false => exact nat_le_or_gt a b h

theorem natMax_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax
  cases natLeBool a b with
  | true => exact hb
  | false => exact ha

/-- Least upper bound (join) of two capability grades used across branches of an `EffTree`. -/
def join (a b : CapGrade) : CapGrade :=
  ⟨Mask64.or a.mask b.mask, natMax a.cost b.cost⟩

theorem le_join_left (a b : CapGrade) : le a (join a b) :=
  ⟨(Bits.andNot_eq_zero_iff_subBool _ _).mpr (Bits.subBool_or_left a.mask b.mask),
   le_natMax_left a.cost b.cost⟩

theorem le_join_right (a b : CapGrade) : le b (join a b) :=
  ⟨(Bits.andNot_eq_zero_iff_subBool _ _).mpr (Bits.subBool_or_right a.mask b.mask),
   le_natMax_right a.cost b.cost⟩

theorem join_lub {a b c : CapGrade} (ha : le a c) (hb : le b c) : le (join a b) c :=
  ⟨(Bits.andNot_eq_zero_iff_subBool _ _).mpr
     (Bits.subBool_or_lub
       ((Bits.andNot_eq_zero_iff_subBool _ _).mp ha.1)
       ((Bits.andNot_eq_zero_iff_subBool _ _).mp hb.1)),
   natMax_le ha.2 hb.2⟩

end CapGrade

/-! ## 3. Lock-Order Deadlock-Freedom Typed POM (`LockGrade`) -/

/-- Strict ascending lock-acquisition interval grade: `empty` or `[lo, hi]` with `lo ≤ hi`. -/
inductive LockGrade where
  | empty
  | span (lo hi : Nat)
deriving DecidableEq, Repr, BEq

namespace LockGrade

def wf : LockGrade → Prop
  | .empty => True
  | .span lo hi => lo ≤ hi

def wfBool : LockGrade → Bool
  | .empty => true
  | .span lo hi => natLeBool lo hi

theorem wfBool_eq_true_iff (g : LockGrade) : g.wfBool = true ↔ g.wf := by
  cases g with
  | empty => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | span lo hi => exact natLeBool_eq_true_iff lo hi

/-- Partial order on `LockGrade`: narrower well-formed interval subsumes into wider interval. -/
def le : LockGrade → LockGrade → Prop
  | .empty, .empty => True
  | .empty, .span lo hi => lo ≤ hi
  | .span _ _, .empty => False
  | .span lo1 hi1, .span lo2 hi2 => lo2 ≤ lo1 ∧ hi1 ≤ hi2 ∧ lo1 ≤ hi1

def leBool : LockGrade → LockGrade → Bool
  | .empty, .empty => true
  | .empty, .span lo hi => natLeBool lo hi
  | .span _ _, .empty => false
  | .span lo1 hi1, .span lo2 hi2 =>
    natLeBool lo2 lo1 && natLeBool hi1 hi2 && natLeBool lo1 hi1

theorem leBool_eq_true_iff (a b : LockGrade) : leBool a b = true ↔ le a b := by
  cases a with
  | empty =>
    cases b with
    | empty => exact ⟨fun _ => trivial, fun _ => rfl⟩
    | span lo hi => exact natLeBool_eq_true_iff lo hi
  | span lo1 hi1 =>
    cases b with
    | empty => exact ⟨fun h => (by cases h), fun h => False.elim h⟩
    | span lo2 hi2 =>
      unfold leBool le
      constructor
      · intro h
        have h1 := (bool_and_eq_true_iff _ _).mp h
        have h2 := (bool_and_eq_true_iff _ _).mp h1.1
        exact ⟨(natLeBool_eq_true_iff _ _).mp h2.1,
               (natLeBool_eq_true_iff _ _).mp h2.2,
               (natLeBool_eq_true_iff _ _).mp h1.2⟩
      · intro h
        exact (bool_and_eq_true_iff _ _).mpr
          ⟨(bool_and_eq_true_iff _ _).mpr
             ⟨(natLeBool_eq_true_iff _ _).mpr h.1,
              (natLeBool_eq_true_iff _ _).mpr h.2.1⟩,
           (natLeBool_eq_true_iff _ _).mpr h.2.2⟩

theorem le_refl {a : LockGrade} (hwf : a.wf) : le a a := by
  cases a with
  | empty => trivial
  | span lo hi => exact ⟨Nat.le_refl lo, Nat.le_refl hi, hwf⟩

theorem le_trans {a b c : LockGrade} (h1 : le a b) (h2 : le b c) : le a c := by
  cases a with
  | empty =>
    cases b with
    | empty => exact h2
    | span lo2 hi2 =>
      cases c with
      | empty => exact False.elim h2
      | span lo3 hi3 => exact Nat.le_trans h2.1 (Nat.le_trans h2.2.2 h2.2.1)
  | span lo1 hi1 =>
    cases b with
    | empty => exact False.elim h1
    | span lo2 hi2 =>
      cases c with
      | empty => exact False.elim h2
      | span lo3 hi3 =>
        exact ⟨Nat.le_trans h2.1 h1.1, Nat.le_trans h1.2.1 h2.2.1, h1.2.2⟩

theorem le_antisymm {a b : LockGrade} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a with
  | empty =>
    cases b with
    | empty => rfl
    | span _ _ => exact False.elim h2
  | span lo1 hi1 =>
    cases b with
    | empty => exact False.elim h1
    | span lo2 hi2 =>
      have hlo : lo1 = lo2 := Nat.le_antisymm h2.1 h1.1
      have hhi : hi1 = hi2 := Nat.le_antisymm h1.2.1 h2.2.1
      rw [hlo, hhi]

/-- Partial sequential lock-order composition: `[lo1, hi1] · [lo2, hi2]` defined iff `hi1 < lo2`. -/
def seq? (a b : LockGrade) : Option LockGrade :=
  match a, b with
  | .empty, .empty => some .empty
  | .empty, .span lo hi =>
    match natLeBool lo hi with
    | true => some (.span lo hi)
    | false => none
  | .span lo hi, .empty =>
    match natLeBool lo hi with
    | true => some (.span lo hi)
    | false => none
  | .span lo1 hi1, .span lo2 hi2 =>
    match natLeBool lo1 hi1 && natLeBool lo2 hi2 && natLeBool (hi1 + 1) lo2 with
    | true => some (.span lo1 hi2)
    | false => none

theorem seq_wf {a b c : LockGrade} (h : seq? a b = some c) : c.wf := by
  cases a with
  | empty =>
    cases b with
    | empty => cases h; trivial
    | span lo hi =>
      dsimp only [seq?] at h
      cases hle : natLeBool lo hi with
      | false => rw [hle] at h; cases h
      | true =>
        rw [hle] at h; cases h
        exact (natLeBool_eq_true_iff lo hi).mp hle
  | span lo1 hi1 =>
    cases b with
    | empty =>
      dsimp only [seq?] at h
      cases hle : natLeBool lo1 hi1 with
      | false => rw [hle] at h; cases h
      | true =>
        rw [hle] at h; cases h
        exact (natLeBool_eq_true_iff lo1 hi1).mp hle
    | span lo2 hi2 =>
      dsimp only [seq?] at h
      cases hcond : (natLeBool lo1 hi1 && natLeBool lo2 hi2 && natLeBool (hi1 + 1) lo2) with
      | false => rw [hcond] at h; cases h
      | true =>
        rw [hcond] at h; cases h
        have hc1 := (bool_and_eq_true_iff _ _).mp hcond
        have hc2 := (bool_and_eq_true_iff _ _).mp hc1.1
        have h1 : lo1 ≤ hi1 := (natLeBool_eq_true_iff _ _).mp hc2.1
        have h2 : lo2 ≤ hi2 := (natLeBool_eq_true_iff _ _).mp hc2.2
        have h3 : hi1 + 1 ≤ lo2 := (natLeBool_eq_true_iff _ _).mp hc1.2
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_lt h3) h2)

theorem seq_mono {a a' b b' c' : LockGrade}
    (ha : le a a') (hb : le b b') (hseq : seq? a' b' = some c') :
    ∃ c, seq? a b = some c ∧ le c c' := by
  cases a with
  | empty =>
    cases a' with
    | empty =>
      cases b with
      | empty =>
        cases b' with
        | empty => cases hseq; exact ⟨.empty, rfl, trivial⟩
        | span lo2' hi2' =>
          dsimp only [seq?] at hseq
          cases hle : natLeBool lo2' hi2' with
          | false => rw [hle] at hseq; cases hseq
          | true =>
            rw [hle] at hseq; cases hseq
            exact ⟨.empty, rfl, (natLeBool_eq_true_iff _ _).mp hle⟩
      | span lo2 hi2 =>
        cases b' with
        | empty => exact False.elim hb
        | span lo2' hi2' =>
          dsimp only [seq?] at hseq
          cases hle : natLeBool lo2' hi2' with
          | false => rw [hle] at hseq; cases hseq
          | true =>
            rw [hle] at hseq; cases hseq
            refine ⟨.span lo2 hi2, ?_, ⟨hb.1, hb.2.1, hb.2.2⟩⟩
            dsimp only [seq?]
            rw [(natLeBool_eq_true_iff lo2 hi2).mpr hb.2.2]
    | span lo1' hi1' =>
      cases b with
      | empty =>
        cases b' with
        | empty =>
          dsimp only [seq?] at hseq
          cases hle : natLeBool lo1' hi1' with
          | false => rw [hle] at hseq; cases hseq
          | true =>
            rw [hle] at hseq; cases hseq
            exact ⟨.empty, rfl, (natLeBool_eq_true_iff _ _).mp hle⟩
        | span lo2' hi2' =>
          dsimp only [seq?] at hseq
          cases hcond : (natLeBool lo1' hi1' && natLeBool lo2' hi2' && natLeBool (hi1' + 1) lo2') with
          | false => rw [hcond] at hseq; cases hseq
          | true =>
            rw [hcond] at hseq; cases hseq
            have hc1 := (bool_and_eq_true_iff _ _).mp hcond
            have hc2 := (bool_and_eq_true_iff _ _).mp hc1.1
            have h1 := (natLeBool_eq_true_iff _ _).mp hc2.1
            have h2 := (natLeBool_eq_true_iff _ _).mp hc2.2
            have h3 := (natLeBool_eq_true_iff _ _).mp hc1.2
            exact ⟨.empty, rfl, Nat.le_trans h1 (Nat.le_trans (Nat.le_of_lt h3) h2)⟩
      | span lo2 hi2 =>
        cases b' with
        | empty => exact False.elim hb
        | span lo2' hi2' =>
          dsimp only [seq?] at hseq
          cases hcond : (natLeBool lo1' hi1' && natLeBool lo2' hi2' && natLeBool (hi1' + 1) lo2') with
          | false => rw [hcond] at hseq; cases hseq
          | true =>
            rw [hcond] at hseq; cases hseq
            have hc1 := (bool_and_eq_true_iff _ _).mp hcond
            have hc2 := (bool_and_eq_true_iff _ _).mp hc1.1
            have h1 := (natLeBool_eq_true_iff _ _).mp hc2.1
            have h3 := (natLeBool_eq_true_iff _ _).mp hc1.2
            refine ⟨.span lo2 hi2, ?_, ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_of_lt h3) hb.1), hb.2.1, hb.2.2⟩⟩
            dsimp only [seq?]
            rw [(natLeBool_eq_true_iff lo2 hi2).mpr hb.2.2]
  | span lo1 hi1 =>
    cases a' with
    | empty => exact False.elim ha
    | span lo1' hi1' =>
      cases b with
      | empty =>
        cases b' with
        | empty =>
          dsimp only [seq?] at hseq
          cases hle : natLeBool lo1' hi1' with
          | false => rw [hle] at hseq; cases hseq
          | true =>
            rw [hle] at hseq; cases hseq
            refine ⟨.span lo1 hi1, ?_, ⟨ha.1, ha.2.1, ha.2.2⟩⟩
            dsimp only [seq?]
            rw [(natLeBool_eq_true_iff lo1 hi1).mpr ha.2.2]
        | span lo2' hi2' =>
          dsimp only [seq?] at hseq
          cases hcond : (natLeBool lo1' hi1' && natLeBool lo2' hi2' && natLeBool (hi1' + 1) lo2') with
          | false => rw [hcond] at hseq; cases hseq
          | true =>
            rw [hcond] at hseq; cases hseq
            have hc1 := (bool_and_eq_true_iff _ _).mp hcond
            have hc2 := (bool_and_eq_true_iff _ _).mp hc1.1
            have h2 := (natLeBool_eq_true_iff _ _).mp hc2.2
            have h3 := (natLeBool_eq_true_iff _ _).mp hc1.2
            refine ⟨.span lo1 hi1, ?_, ⟨ha.1, Nat.le_trans ha.2.1 (Nat.le_trans (Nat.le_of_lt h3) h2), ha.2.2⟩⟩
            dsimp only [seq?]
            rw [(natLeBool_eq_true_iff lo1 hi1).mpr ha.2.2]
      | span lo2 hi2 =>
        cases b' with
        | empty => exact False.elim hb
        | span lo2' hi2' =>
          dsimp only [seq?] at hseq
          cases hcond : (natLeBool lo1' hi1' && natLeBool lo2' hi2' && natLeBool (hi1' + 1) lo2') with
          | false => rw [hcond] at hseq; cases hseq
          | true =>
            rw [hcond] at hseq; cases hseq
            have hc1 := (bool_and_eq_true_iff _ _).mp hcond
            have h3 : hi1' + 1 ≤ lo2' := (natLeBool_eq_true_iff _ _).mp hc1.2
            have hlt : hi1 + 1 ≤ lo2 := Nat.le_trans (Nat.succ_le_succ ha.2.1) (Nat.le_trans h3 hb.1)
            have hspan : lo1 ≤ hi2 := Nat.le_trans ha.2.2 (Nat.le_trans (Nat.le_of_lt hlt) hb.2.2)
            refine ⟨.span lo1 hi2, ?_, ⟨ha.1, hb.2.1, hspan⟩⟩
            dsimp only [seq?]
            rw [(natLeBool_eq_true_iff lo1 hi1).mpr ha.2.2,
                (natLeBool_eq_true_iff lo2 hi2).mpr hb.2.2,
                (natLeBool_eq_true_iff (hi1 + 1) lo2).mpr hlt]
            rfl

/-- TC3b (Strict Transitivity / Deadlock Freedom):
Three strictly ascending lock intervals can never close into a deadlock cycle. -/
theorem lock_strict_trans_no_cycle {lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) (hw3 : lo3 ≤ hi3)
    (h12 : hi1 < lo2) (h23 : hi2 < lo3) :
    ¬ (hi3 < lo1) := by
  intro h31
  have hlo1_lt_lo2 : lo1 < lo2 := Nat.lt_of_le_of_lt hw1 h12
  have hlo1_lt_lo3 : lo1 < lo3 := Nat.lt_trans hlo1_lt_lo2 (Nat.lt_of_le_of_lt hw2 h23)
  have hlo1_lt_hi3 : lo1 < hi3 + 1 := Nat.lt_of_lt_of_le hlo1_lt_lo3 (Nat.le_trans hw3 (Nat.le_succ hi3))
  have hlo1_le_hi3 : lo1 ≤ hi3 := Nat.le_of_lt_succ hlo1_lt_hi3
  exact Nat.lt_irrefl lo1 (Nat.lt_of_le_of_lt hlo1_le_hi3 h31)

/-- TC3b (Operational No-Cycle Composition Theorem):
No non-empty composed chain `a · b` can legally re-acquire `a` in a cycle `(a · b) · a`. -/
theorem lock_composed_chain_no_cycle {lo1 hi1 lo2 hi2 : Nat} {c : LockGrade}
    (h12 : seq? (.span lo1 hi1) (.span lo2 hi2) = some c) :
    seq? c (.span lo1 hi1) = none := by
  dsimp only [seq?] at h12
  cases hcond : (natLeBool lo1 hi1 && natLeBool lo2 hi2 && natLeBool (hi1 + 1) lo2) with
  | false => rw [hcond] at h12; cases h12
  | true =>
    rw [hcond] at h12; cases h12
    have hc1 := (bool_and_eq_true_iff _ _).mp hcond
    have hc2 := (bool_and_eq_true_iff _ _).mp hc1.1
    have h1 : lo1 ≤ hi1 := (natLeBool_eq_true_iff _ _).mp hc2.1
    have h2 : lo2 ≤ hi2 := (natLeBool_eq_true_iff _ _).mp hc2.2
    have h3 : hi1 < lo2 := (natLeBool_eq_true_iff _ _).mp hc1.2
    have hlo1_lt_hi2 : lo1 < hi2 := Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h3 h2)
    dsimp only [seq?]
    cases hcyc : (natLeBool lo1 hi2 && natLeBool lo1 hi1 && natLeBool (hi2 + 1) lo1) with
    | false => rfl
    | true =>
      have hcy1 := (bool_and_eq_true_iff _ _).mp hcyc
      have hback : hi2 < lo1 := (natLeBool_eq_true_iff _ _).mp hcy1.2
      exact False.elim (Nat.lt_irrefl lo1 (Nat.lt_trans hlo1_lt_hi2 hback))

/-- BUG3 Refutation: Lock-order inversion acquiring lock 5 then lock 2 is rejected. -/
theorem bug3_lock_inversion_rejected :
    seq? (.span 5 5) (.span 2 2) = none := rfl

/-- Three-lock cycle `[1,2] · [3,4] · [0,0]` is rejected. -/
theorem lock_cycle_3_rejected :
    (match seq? (.span 1 2) (.span 3 4) with
     | some c => seq? c (.span 0 0)
     | none => none) = none := rfl

end LockGrade

end TypeConfGuard
