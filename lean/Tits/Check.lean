import Tits.Confluence
import Tits.Phase
import Mathlib.Data.Fintype.Prod

/-! # Certificate checking

`tits certify` prints the initial net, every rule instance it used, and the final
net. `check` replays them. `check_sound` says what an accepted certificate proves. -/

namespace Tits
open Relation Multiset

variable {G : Type*} [Dual G] [DecidableEq G]

instance (a b : Name × Name × G) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a = b ∨ (a.1 = b.2.1 ∧ a.2.1 = b.1 ∧ a.2.2 = σ b.2.2)))

instance [Fintype G] (a b : G) : Decidable (a ≈ b) :=
  decidable_of_iff ((∃ c : G, c * a * c⁻¹ = b) ∨ ∃ c : G, c * a * c⁻¹ = σ b) (by
    change _ ↔ IsConj a b ∨ IsConj a (σ b)
    rw [isConj_iff, isConj_iff])

instance [Fintype G] : DecidableEq (Item G)
  | .cell a, .cell b => decidable_of_iff (a = b) (by simp)
  | .wire a, .wire b => decidable_of_iff (a = b) (by simp)
  | .loop a, .loop b => decidable_of_iff (a = b) (by simp)
  | .cell _, .wire _ => isFalse (by simp)
  | .cell _, .loop _ => isFalse (by simp)
  | .wire _, .cell _ => isFalse (by simp)
  | .wire _, .loop _ => isFalse (by simp)
  | .loop _, .cell _ => isFalse (by simp)
  | .loop _, .wire _ => isFalse (by simp)

/-- One claimed rule instance. -/
inductive Act (G : Type*)
  | meet (A B : Cell) (g : G)
  | fuse (x y z : Name) (g h : G)

variable [Fintype G]

def replace (L R s : Net G) : Option (Net G) := if L ≤ s then some (R + (s - L)) else none

def Act.run (s : Net G) : Act G → Option (Net G)
  | .meet A B g => replace {.cell A, .cell B, wire A.principal B.principal g} (Tits.meet A B g) s
  | .fuse x y z g h =>
    if x ≠ y ∧ z ≠ y then replace {wire x y g, wire y z h} {out x z (g * h)} s else none

theorem replace_step {L R s t : Net G} (r : Rule L R) (h : replace L R s = some t) : Step s t := by
  unfold replace at h
  split at h
  · rename_i hle
    cases h
    exact ⟨L, R, s - L, r, (add_tsub_cancel_of_le hle).symm, rfl⟩
  · cases h

theorem Act.run_step {a : Act G} {s t : Net G} (h : a.run s = some t) : Step s t := by
  cases a with
  | meet A B g => exact replace_step (.meet A B g) h
  | fuse x y z g k =>
    simp only [Act.run] at h
    split at h
    · rename_i hn; exact replace_step (.fuse x y z g k hn.1 hn.2) h
    · cases h

def runAll : List (Act G) → Net G → Option (Net G)
  | [], s => some s
  | a :: as, s => (a.run s).bind (runAll as)

theorem runAll_steps : ∀ {as : List (Act G)} {s t : Net G}, runAll as s = some t →
    RelatesInSteps Step s t as.length
  | [], s, t, h => by cases h; exact .refl _
  | a :: as, s, t, h => by
    simp only [runAll, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h2⟩ := h
    exact RelatesInSteps.head _ _ _ _ (Act.run_step h1) (runAll_steps h2)

def Name.isPort : Name → Bool
  | .port _ _ => true
  | .new _ _ _ => false

/-- Source programs: only written ports, each used at most twice. -/
def Initial (s : Net G) : Prop :=
  (∀ x ∈ names s, count x (names s) ≤ 2) ∧ ∀ x ∈ names s, x.isPort = true

instance (s : Net G) : Decidable (Initial s) := inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq G] [Fintype G] in
theorem Initial.wf {s : Net G} (h : Initial s) : WF s := by
  refine ⟨fun x => ?_, fun x _ y hy hs => ?_⟩
  · by_cases hx : x ∈ names s
    · exact h.1 x hx
    · simp [count_eq_zero.2 hx]
  · have := h.2 y hy
    cases hs <;> simp [Name.isPort] at this

def Item.isWire : Item G → Bool
  | .wire _ => true
  | _ => false
def Item.principals : Item G → List Name
  | .cell c => [c.principal]
  | _ => []

/-- Two wires share a name, or a wire joins two principal ports. -/
def HasRedex (s : Net G) : Prop :=
  (∃ i ∈ s, i.isWire = true ∧ ∃ j ∈ s.erase i, j.isWire = true ∧ ∃ y ∈ i.names, y ∈ j.names) ∨
  ∃ k ∈ s, k.isWire = true ∧ ∃ i ∈ s, ∃ p ∈ i.principals, p ∈ k.names ∧
    ∃ j ∈ s.erase i, ∃ q ∈ j.principals, k.names = {p, q}

instance (s : Net G) : Decidable (HasRedex s) :=
  have (i j : Item G) : Decidable (∃ y ∈ i.names, y ∈ j.names) :=
    Multiset.decidableExistsMultiset
  have (i : Item G) : Decidable (∃ j ∈ s.erase i, j.isWire = true ∧ ∃ y ∈ i.names, y ∈ j.names) :=
    Multiset.decidableExistsMultiset
  have : Decidable (∃ i ∈ s, i.isWire = true ∧ ∃ j ∈ s.erase i, j.isWire = true ∧
      ∃ y ∈ i.names, y ∈ j.names) := Multiset.decidableExistsMultiset
  have (i k : Item G) (p : Name) :
      Decidable (∃ j ∈ s.erase i, ∃ q ∈ j.principals, k.names = {p, q}) :=
    Multiset.decidableExistsMultiset
  have (k : Item G) : Decidable (∃ i ∈ s, ∃ p ∈ i.principals, p ∈ k.names ∧
      ∃ j ∈ s.erase i, ∃ q ∈ j.principals, k.names = {p, q}) := Multiset.decidableExistsMultiset
  have : Decidable (∃ k ∈ s, k.isWire = true ∧ ∃ i ∈ s, ∃ p ∈ i.principals, p ∈ k.names ∧
      ∃ j ∈ s.erase i, ∃ q ∈ j.principals, k.names = {p, q}) := Multiset.decidableExistsMultiset
  inferInstanceAs (Decidable (_ ∨ _))

theorem normal_of_not_hasRedex {s : Net G} (h : ¬ HasRedex s) : Normal Step s := by
  rintro ⟨t, L, R, C, r, rfl, rfl⟩
  apply h
  cases r with
  | fuse x y z g k hx hz =>
    left
    exact ⟨wire x y g, by simp, rfl, wire y z k, by simp [insert_eq_cons, cons_add], rfl, y,
      by simp, by simp⟩
  | meet A B g =>
    right
    exact ⟨wire A.principal B.principal g, by simp, rfl, .cell A, by simp, A.principal,
      by simp [Item.principals], by simp, .cell B, by simp [insert_eq_cons, cons_add],
      B.principal, by simp [Item.principals], rfl⟩

def check (s : Net G) (as : List (Act G)) (t : Net G) : Bool :=
  decide (Initial s) && decide (runAll as s = some t) && decide (¬ HasRedex t)

/-- An accepted certificate proves that `t` is *the* normal form of `s`: any other
reduction from `s` has at most as many steps, and continues to `t`. -/
theorem check_sound {s t : Net G} {as : List (Act G)} (h : check s as t = true) :
    RelatesInSteps Step s t as.length ∧ Normal Step t ∧
    ∀ {m u}, RelatesInSteps Step s u m → m ≤ as.length ∧ RelatesInSteps Step u t (as.length - m) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have r := runAll_steps h2
  have n := normal_of_not_hasRedex h3
  exact ⟨r, n, uniform h1.wf r n⟩

instance {N : ℕ} [NeZero N] : Fintype (Phase N) :=
  Fintype.ofEquiv (ZMod N × (ZMod N)ˣ)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun p => (p.rot, p.gal)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

end Tits
