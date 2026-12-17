/-!
# TypeConfGuard.IFCLatticeCore

Constructive Pure-Init Lean 4.37.0 formalization of the two-axis Information-Flow
Control (IFC) security lattice `SecLabel = Conf × Taint`, its partial order `flowLe`,
lattice join/meet operations, TC1 soundness theorems, and BUG4 / secret-leak refutations.

Zero Mathlib, zero `sorryAx`, zero `native_decide`, zero `bv_decide`, zero `grind`,
and strictly zero `Classical.choice`.
-/

namespace TypeConfGuard

/-- Confidentiality axis: `low` (0, public) ≤ `high` (1, secret). -/
inductive Conf where
  | low
  | high
deriving DecidableEq, Repr, BEq

/-- Integrity/taint axis: `trusted` (0, endorsed) ≤ `untrusted` (1, tainted). -/
inductive Taint where
  | trusted
  | untrusted
deriving DecidableEq, Repr, BEq

/-- Two-axis IFC security label `(conf, taint)`. -/
structure SecLabel where
  conf : Conf
  taint : Taint
deriving DecidableEq, Repr, BEq

namespace Conf

def toNat : Conf → Nat
  | .low => 0
  | .high => 1

def fromNat (n : Nat) : Conf :=
  match n with
  | 0 => .low
  | _ => .high

def le : Conf → Conf → Prop
  | .low, _ => True
  | .high, .high => True
  | .high, .low => False

def leBool : Conf → Conf → Bool
  | .low, _ => true
  | .high, .high => true
  | .high, .low => false

def join : Conf → Conf → Conf
  | .low, .low => .low
  | .low, .high => .high
  | .high, .low => .high
  | .high, .high => .high

def meet : Conf → Conf → Conf
  | .high, .high => .high
  | .low, .low => .low
  | .low, .high => .low
  | .high, .low => .low

theorem le_iff_toNat_le (a b : Conf) : le a b ↔ a.toNat ≤ b.toNat := by
  cases a <;> cases b
  · exact ⟨fun _ => Nat.le_refl 0, fun _ => trivial⟩
  · exact ⟨fun _ => Nat.zero_le 1, fun _ => trivial⟩
  · exact ⟨fun h => False.elim h, fun h => (by cases h)⟩
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => trivial⟩

theorem leBool_eq_true_iff (a b : Conf) : leBool a b = true ↔ le a b := by
  cases a <;> cases b
  · exact ⟨fun _ => trivial, fun _ => rfl⟩
  · exact ⟨fun _ => trivial, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  · exact ⟨fun _ => trivial, fun _ => rfl⟩

theorem le_refl (a : Conf) : le a a := by
  cases a <;> trivial

theorem le_antisymm {a b : Conf} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim h2
  · exact False.elim h1
  · rfl

theorem le_trans {a b c : Conf} (h1 : le a b) (h2 : le b c) : le a c := by
  cases a <;> cases b <;> cases c
  · trivial
  · trivial
  · exact False.elim h2
  · trivial
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h2
  · trivial

theorem le_join_left (a b : Conf) : le a (join a b) := by
  cases a <;> cases b <;> trivial

theorem le_join_right (a b : Conf) : le b (join a b) := by
  cases a <;> cases b <;> trivial

theorem join_lub {a b c : Conf} (ha : le a c) (hb : le b c) : le (join a b) c := by
  cases a <;> cases b <;> cases c
  · trivial
  · trivial
  · exact hb
  · trivial
  · exact ha
  · trivial
  · exact ha
  · trivial

end Conf

namespace Taint

def toNat : Taint → Nat
  | .trusted => 0
  | .untrusted => 1

def fromNat (n : Nat) : Taint :=
  match n with
  | 0 => .trusted
  | _ => .untrusted

def le : Taint → Taint → Prop
  | .trusted, _ => True
  | .untrusted, .untrusted => True
  | .untrusted, .trusted => False

def leBool : Taint → Taint → Bool
  | .trusted, _ => true
  | .untrusted, .untrusted => true
  | .untrusted, .trusted => false

def join : Taint → Taint → Taint
  | .trusted, .trusted => .trusted
  | .trusted, .untrusted => .untrusted
  | .untrusted, .trusted => .untrusted
  | .untrusted, .untrusted => .untrusted

def meet : Taint → Taint → Taint
  | .untrusted, .untrusted => .untrusted
  | .trusted, .trusted => .trusted
  | .trusted, .untrusted => .trusted
  | .untrusted, .trusted => .trusted

theorem le_iff_toNat_le (a b : Taint) : le a b ↔ a.toNat ≤ b.toNat := by
  cases a <;> cases b
  · exact ⟨fun _ => Nat.le_refl 0, fun _ => trivial⟩
  · exact ⟨fun _ => Nat.zero_le 1, fun _ => trivial⟩
  · exact ⟨fun h => False.elim h, fun h => (by cases h)⟩
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => trivial⟩

theorem leBool_eq_true_iff (a b : Taint) : leBool a b = true ↔ le a b := by
  cases a <;> cases b
  · exact ⟨fun _ => trivial, fun _ => rfl⟩
  · exact ⟨fun _ => trivial, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  · exact ⟨fun _ => trivial, fun _ => rfl⟩

theorem le_refl (a : Taint) : le a a := by
  cases a <;> trivial

theorem le_antisymm {a b : Taint} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim h2
  · exact False.elim h1
  · rfl

theorem le_trans {a b c : Taint} (h1 : le a b) (h2 : le b c) : le a c := by
  cases a <;> cases b <;> cases c
  · trivial
  · trivial
  · exact False.elim h2
  · trivial
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h2
  · trivial

theorem le_join_left (a b : Taint) : le a (join a b) := by
  cases a <;> cases b <;> trivial

theorem le_join_right (a b : Taint) : le b (join a b) := by
  cases a <;> cases b <;> trivial

theorem join_lub {a b c : Taint} (ha : le a c) (hb : le b c) : le (join a b) c := by
  cases a <;> cases b <;> cases c
  · trivial
  · trivial
  · exact hb
  · trivial
  · exact ha
  · trivial
  · exact ha
  · trivial

end Taint

/-- Information-flow partial order `a ⊑ b` forbidding High→Low and Untrusted→Trusted flows. -/
def flowLe (a b : SecLabel) : Prop :=
  Conf.le a.conf b.conf ∧ Taint.le a.taint b.taint

/-- Executable decidable boolean flow check matching `flowLe`. -/
def flowLeBool (a b : SecLabel) : Bool :=
  Conf.leBool a.conf b.conf && Taint.leBool a.taint b.taint

/-- Least upper bound (join) on `SecLabel`. -/
def SecLabel.join (a b : SecLabel) : SecLabel :=
  ⟨Conf.join a.conf b.conf, Taint.join a.taint b.taint⟩

/-- Greatest lower bound (meet) on `SecLabel`. -/
def SecLabel.meet (a b : SecLabel) : SecLabel :=
  ⟨Conf.meet a.conf b.conf, Taint.meet a.taint b.taint⟩

def SecLabel.bot : SecLabel := ⟨.low, .trusted⟩
def SecLabel.top : SecLabel := ⟨.high, .untrusted⟩

theorem bool_and_eq_true_iff (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y
  · exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem flowLeBool_eq_true_iff (a b : SecLabel) : flowLeBool a b = true ↔ flowLe a b := by
  constructor
  · intro h
    have h2 := (bool_and_eq_true_iff (Conf.leBool a.conf b.conf) (Taint.leBool a.taint b.taint)).mp h
    exact ⟨(Conf.leBool_eq_true_iff a.conf b.conf).mp h2.1,
           (Taint.leBool_eq_true_iff a.taint b.taint).mp h2.2⟩
  · intro h
    exact (bool_and_eq_true_iff (Conf.leBool a.conf b.conf) (Taint.leBool a.taint b.taint)).mpr
      ⟨(Conf.leBool_eq_true_iff a.conf b.conf).mpr h.1,
       (Taint.leBool_eq_true_iff a.taint b.taint).mpr h.2⟩

/-- TC1a: Reflexivity of the IFC flow order. -/
theorem flowLe_refl (a : SecLabel) : flowLe a a :=
  ⟨Conf.le_refl a.conf, Taint.le_refl a.taint⟩

/-- TC1b: Antisymmetry of the IFC flow order. -/
theorem flowLe_antisymm {a b : SecLabel} (h1 : flowLe a b) (h2 : flowLe b a) : a = b := by
  cases a with
  | mk ca ta =>
    cases b with
    | mk cb tb =>
      have hc : ca = cb := Conf.le_antisymm h1.1 h2.1
      have ht : ta = tb := Taint.le_antisymm h1.2 h2.2
      rw [hc, ht]

/-- TC1c: Transitivity of the IFC flow order. -/
theorem flowLe_trans {a b c : SecLabel} (h1 : flowLe a b) (h2 : flowLe b c) : flowLe a c :=
  ⟨Conf.le_trans h1.1 h2.1, Taint.le_trans h1.2 h2.2⟩

/-- TC1d: Join is an upper bound (left). -/
theorem flowLe_join_left (a b : SecLabel) : flowLe a (SecLabel.join a b) :=
  ⟨Conf.le_join_left a.conf b.conf, Taint.le_join_left a.taint b.taint⟩

/-- TC1e: Join is an upper bound (right). -/
theorem flowLe_join_right (a b : SecLabel) : flowLe b (SecLabel.join a b) :=
  ⟨Conf.le_join_right a.conf b.conf, Taint.le_join_right a.taint b.taint⟩

/-- TC1f: Join is the least upper bound (closure under lattice join). -/
theorem flowLe_join_lub {a b c : SecLabel} (ha : flowLe a c) (hb : flowLe b c) :
    flowLe (SecLabel.join a b) c :=
  ⟨Conf.join_lub ha.1 hb.1, Taint.join_lub ha.2 hb.2⟩

theorem flowLe_bot (a : SecLabel) : flowLe SecLabel.bot a := by
  cases a with
  | mk c t =>
    cases c <;> cases t <;> exact ⟨trivial, trivial⟩

theorem flowLe_top (a : SecLabel) : flowLe a SecLabel.top := by
  cases a with
  | mk c t =>
    cases c <;> cases t <;> exact ⟨trivial, trivial⟩

/-- BUG4 Refutation: Unendorsed untrusted taint can never flow into a trusted sink. -/
theorem bug4_untrusted_cannot_flow_to_trusted (c1 c2 : Conf) :
    ¬ flowLe ⟨c1, .untrusted⟩ ⟨c2, .trusted⟩ :=
  fun h => h.2

/-- Secret confidentiality refutation: High confidentiality can never flow to a Low sink. -/
theorem secret_cannot_flow_to_public (t1 t2 : Taint) :
    ¬ flowLe ⟨.high, t1⟩ ⟨.low, t2⟩ :=
  fun h => h.1

end TypeConfGuard
