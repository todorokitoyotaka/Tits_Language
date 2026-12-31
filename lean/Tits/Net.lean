import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.UnionInter

/-! # Tits nets

A net is a multiset of cells, labelled wires and closed loops. Labels live in any
group `G` with an involutive anti-automorphism `σ`: walking a wire labelled `g`
backwards reads `σ g`. Everything here is independent of the concrete `G`. -/

namespace Tits

/-- A port name. `port` is written by the programmer; `new p q k` is created when
the cells with principal ports `p` and `q` commute. -/
inductive Name
  | port (node idx : Nat)
  | new (p q : Name) (k : Fin 8)
  deriving DecidableEq, Repr

/-- A group with an involutive anti-automorphism. -/
class Dual (G : Type*) extends Group G where
  σ : G → G
  σ_σ : ∀ g, σ (σ g) = g
  σ_mul : ∀ g h, σ (g * h) = σ h * σ g

export Dual (σ σ_σ σ_mul)
attribute [simp] σ_σ

variable {G : Type*} [Dual G]

/-- The two readings of one wire. -/
def WireRel (w v : Name × Name × G) : Prop :=
  w = v ∨ (w.1 = v.2.1 ∧ w.2.1 = v.1 ∧ w.2.2 = σ v.2.2)

instance wireSetoid (G : Type*) [Dual G] : Setoid (Name × Name × G) where
  r := WireRel
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro ⟨a, b, g⟩ ⟨c, d, h⟩ (h1 | ⟨h1, h2, h3⟩)
        · exact .inl h1.symm
        · simp only at h1 h2 h3; subst h1 h2 h3; exact .inr ⟨rfl, rfl, by simp⟩
      trans := by
        rintro ⟨a, b, g⟩ ⟨c, d, h⟩ ⟨e, f, k⟩ (h1 | ⟨h1, h2, h3⟩) (k1 | ⟨k1, k2, k3⟩)
        · exact .inl (h1.trans k1)
        · cases h1; exact .inr ⟨k1, k2, k3⟩
        · cases k1; exact .inr ⟨h1, h2, h3⟩
        · simp only at h1 h2 h3 k1 k2 k3; subst h1 h2 h3 k1 k2 k3; exact .inl (by simp) }

/-- A loop has no base point and no direction. -/
def LoopRel (g h : G) : Prop := IsConj g h ∨ IsConj g (σ h)

theorem isConj_σ {g h : G} (H : IsConj g h) : IsConj (σ g) (σ h) := by
  rw [isConj_iff] at H ⊢
  obtain ⟨c, rfl⟩ := H
  have h1 : σ (1 : G) = 1 := by
    have := σ_mul (1 : G) 1
    simpa using this
  have hc : σ c⁻¹ * σ c = 1 := by rw [← σ_mul]; simp [h1]
  refine ⟨σ c⁻¹, ?_⟩
  rw [σ_mul, σ_mul, ← eq_inv_of_mul_eq_one_right hc, mul_assoc]

instance loopSetoid (G : Type*) [Dual G] : Setoid G where
  r := LoopRel
  iseqv :=
    { refl := fun _ => .inl (IsConj.refl _)
      symm := by
        rintro g h (H | H)
        · exact .inl H.symm
        · exact .inr (by simpa using (isConj_σ H).symm)
      trans := by
        rintro g h k (H | H) (K | K)
        · exact .inl (H.trans K)
        · exact .inr (H.trans K)
        · exact .inr (H.trans (isConj_σ K))
        · exact .inl (by simpa using H.trans (isConj_σ K)) }

/-- `zero` is the basepoint, `tri true` is `Pair`, `tri false` is `Fork`. -/
inductive Cell
  | zero (p : Name)
  | tri (pair : Bool) (p a b : Name)
  deriving DecidableEq, Repr

namespace Cell
def principal : Cell → Name
  | zero p => p
  | tri _ p _ _ => p
def names : Cell → Multiset Name
  | zero p => {p}
  | tri _ p a b => {p, a, b}
theorem principal_mem (c : Cell) : c.principal ∈ c.names := by cases c <;> simp [principal, names]
end Cell

inductive Item (G : Type*) [Dual G]
  | cell (c : Cell)
  | wire (w : Quotient (wireSetoid G))
  | loop (l : Quotient (loopSetoid G))

def wire (x y : Name) (g : G) : Item G := .wire (Quotient.mk _ (x, y, g))
def loop (g : G) : Item G := .loop (Quotient.mk _ g)

theorem wire_flip (x y : Name) (g : G) : wire x y g = wire y x (σ g) := by
  unfold wire; congr 1; exact Quotient.sound (.inr ⟨rfl, rfl, by simp⟩)

theorem wire_eq {x y a b : Name} {g h : G} (H : wire x y g = wire a b h) :
    (x = a ∧ y = b ∧ g = h) ∨ (x = b ∧ y = a ∧ g = σ h) := by
  unfold wire at H
  rcases Quotient.exact (Item.wire.inj H) with H | H
  · left; simpa using H
  · right; exact H

theorem loop_comm (g h : G) : loop (g * h) = loop (h * g) := by
  unfold loop; congr 1
  exact Quotient.sound (.inl (isConj_iff.2 ⟨g⁻¹, by simp [mul_assoc]⟩))

theorem loop_σ (g : G) : loop (σ g) = loop g := by
  unfold loop; congr 1; exact Quotient.sound (.inr (IsConj.refl _))

def Item.names : Item G → Multiset Name
  | .cell c => c.names
  | .wire w => Quotient.lift (fun v : Name × Name × G => ({v.1, v.2.1} : Multiset Name)) (by
      rintro ⟨a, b, g⟩ ⟨c, d, h⟩ (H | ⟨h1, h2, _⟩)
      · cases H; rfl
      · simp only at h1 h2; subst h1 h2; exact Multiset.pair_comm _ _) w
  | .loop _ => 0

@[simp] theorem names_wire (x y : Name) (g : G) : (wire x y g).names = {x, y} := rfl
@[simp] theorem names_loop (g : G) : (loop g).names = 0 := rfl
@[simp] theorem names_cell (c : Cell) : (Item.cell c : Item G).names = c.names := rfl

abbrev Net (G : Type*) [Dual G] := Multiset (Item G)

def names (s : Net G) : Multiset Name := s.bind Item.names

@[simp] theorem names_add (s t : Net G) : names (s + t) = names s + names t := Multiset.add_bind _ _ _
@[simp] theorem names_cons (i : Item G) (s : Net G) : names (i ::ₘ s) = i.names + names s :=
  Multiset.cons_bind _ _ _
@[simp] theorem names_zero : names (0 : Net G) = 0 := rfl
@[simp] theorem names_singleton (i : Item G) : names ({i} : Net G) = i.names := by simp [names]

/-- `Pair` (`p; a b`) meets `Fork` (`q; c d`): each passes through the other, and
the label is copied to the four inner wires. -/
def commute (p a b q c d : Name) (g : G) : Net G :=
  let n := Name.new p q
  {.cell (.tri false a (n 0) (n 1)), .cell (.tri false b (n 2) (n 3)),
   .cell (.tri true c (n 4) (n 5)), .cell (.tri true d (n 6) (n 7)),
   wire (n 0) (n 4) g, wire (n 1) (n 6) g, wire (n 2) (n 5) g, wire (n 3) (n 7) g}

/-- The result of two cells meeting along a wire labelled `g`. Total: no pair of
cells is stuck. -/
def meet : Cell → Cell → G → Net G
  | .zero _, .zero _, _ => 0
  | .zero _, .tri _ _ a b, _ => {.cell (.zero a), .cell (.zero b)}
  | .tri _ _ a b, .zero _, _ => {.cell (.zero a), .cell (.zero b)}
  | .tri true _ a b, .tri true _ c d, g => {wire a c g, wire b d g}
  | .tri false _ a b, .tri false _ c d, g => {wire a c g, wire b d g}
  | .tri true p a b, .tri false q c d, g => commute p a b q c d g
  | .tri false q c d, .tri true p a b, g => commute p a b q c d (σ g)

theorem meet_symm (A B : Cell) (g : G) : meet B A (σ g) = meet A B g := by
  rcases A with p | ⟨_ | _, p, a, b⟩ <;> rcases B with q | ⟨_ | _, q, c, d⟩ <;>
    simp [meet, ← wire_flip]

/-- Joining two wires at `y` gives a wire, or a loop if the far ends agree. -/
def out (x z : Name) (g : G) : Item G := if x = z then loop g else wire x z g

theorem out_symm (x z : Name) (g : G) : out z x (σ g) = out x z g := by
  unfold out
  by_cases h : x = z
  · simp [h, loop_σ]
  · simp [h, Ne.symm h, ← wire_flip]

inductive Rule : Net G → Net G → Prop
  | meet (A B : Cell) (g : G) :
      Rule {.cell A, .cell B, wire A.principal B.principal g} (meet A B g)
  | fuse (x y z : Name) (g h : G) (hx : x ≠ y) (hz : z ≠ y) :
      Rule {wire x y g, wire y z h} {out x z (g * h)}

/-- One rule applied anywhere in a net. -/
def Step (s t : Net G) : Prop := ∃ L R C, Rule L R ∧ s = L + C ∧ t = R + C

end Tits
