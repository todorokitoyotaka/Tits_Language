import Tits.Net
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.RelatesInSteps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Uniform confluence of Tits nets

`diamond`: two different steps from a well-formed net are joined by exactly one
step on each side, with equality of nets and not just isomorphism. Hence normal
forms are unique and every reduction to normal form has the same length. -/

namespace Tits
open Relation Multiset
variable {G : Type*} [Dual G]

/-- `x` is a strict ancestor of `y`. -/
inductive Sub : Name → Name → Prop
  | left (p q k) : Sub p (.new p q k)
  | right (p q k) : Sub q (.new p q k)
  | inl {x p} (q k) : Sub x p → Sub x (.new p q k)
  | inr {x q} (p k) : Sub x q → Sub x (.new p q k)

theorem Sub.size {x y} (h : Sub x y) : sizeOf x < sizeOf y := by
  induction h <;> simp only [Name.new.sizeOf_spec] <;> omega

theorem Sub.new_iff {x p q k} : Sub x (.new p q k) ↔ x = p ∨ x = q ∨ Sub x p ∨ Sub x q := by
  constructor
  · rintro (_ | _ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> simp_all
  · rintro (rfl | rfl | h | h)
    exacts [.left _ _ _, .right _ _ _, .inl _ _ h, .inr _ _ h]

theorem Sub.trans {x y z} (h : Sub x y) (h' : Sub y z) : Sub x z := by
  induction h' with
  | left q k => exact .inl _ _ h
  | right p k => exact .inr _ _ h
  | inl _ _ _ ih => exact .inl _ _ (ih h)
  | inr _ _ _ ih => exact .inr _ _ (ih h)

/-- Each name is used at most twice, and no live name is an ancestor of another. -/
structure WF (s : Net G) : Prop where
  linear : ∀ x, count x (names s) ≤ 2
  fresh : ∀ x ∈ names s, ∀ y ∈ names s, ¬ Sub x y

theorem mem_names {s : Net G} {i : Item G} {x} (hi : i ∈ s) (hx : x ∈ i.names) : x ∈ names s :=
  mem_bind.2 ⟨i, hi, hx⟩

/-- If `L` already uses `x` twice, everything touching `x` is in `L`. -/
theorem full {L C : Net G} (lin : ∀ x, count x (names (L + C)) ≤ 2) {x}
    (h2 : 2 ≤ count x (names L)) {k} (hk : k ∈ L + C) (hx : x ∈ k.names) : k ∈ L := by
  rcases mem_add.1 hk with h | h
  · exact h
  · have := lin x
    have h1 : 0 < count x (names C) := count_pos.2 (mem_names h hx)
    rw [names_add, count_add] at this; omega

theorem cell_ne_wire (c : Cell) (x y) (g : G) : (Item.cell c : Item G) ≠ wire x y g := by
  simp [wire]

theorem count_principal (A : Cell) : 1 ≤ count A.principal A.names :=
  one_le_count_iff_mem.2 A.principal_mem

section
variable {A B : Cell} {g : G}

theorem meet_left (A B : Cell) (g : G) : 2 ≤ count A.principal
    (names ({.cell A, .cell B, wire A.principal B.principal g} : Net G)) := by
  have := count_principal A
  simp [count_cons]; omega

theorem meet_right (A B : Cell) (g : G) : 2 ≤ count B.principal
    (names ({.cell A, .cell B, wire A.principal B.principal g} : Net G)) := by
  have := count_principal B
  simp [count_cons]; omega

theorem meet_ne {C : Net G}
    (lin : ∀ x, count x (names (({.cell A, .cell B, wire A.principal B.principal g} : Net G) + C)) ≤ 2) :
    A.principal ≠ B.principal := by
  intro h
  have h1 := lin A.principal
  have h2 := count_principal A
  have h3 := count_principal B
  rw [← h] at h3
  simp only [insert_eq_cons, cons_add, singleton_add, names_cons, names_cell, names_wire, ← h,
    count_add, count_cons, count_singleton, ite_true] at h1
  omega
end

theorem fuse_two (x y z : Name) (g h : G) :
    2 ≤ count y (names ({wire x y g, wire y z h} : Net G)) := by
  simp [count_cons]; omega

/-- Put the shared wire of a fusion first. -/
theorem fuse_at {x y z : Name} {g h : G} (hx : x ≠ y) (hz : z ≠ y) {i}
    (hi : i ∈ ({wire x y g, wire y z h} : Net G)) :
    ∃ x' z' g' h', i = wire x' y g' ∧ ({wire x y g, wire y z h} : Net G) = {i, wire y z' h'} ∧
      out x z (g * h) = out x' z' (g' * h') ∧ x' ≠ y ∧ z' ≠ y := by
  simp only [insert_eq_cons, mem_cons, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨x, z, g, h, rfl, rfl, rfl, hx, hz⟩
  · refine ⟨z, x, σ h, σ g, wire_flip _ _ _, ?_, ?_, hz, hx⟩
    · rw [← wire_flip x y g]; exact pair_comm _ _
    · rw [← σ_mul, out_symm]

theorem meet_meet {A B A' B' : Cell} {g g' : G} {C C' : Net G}
    (lin : ∀ x, count x (names (({.cell A, .cell B, wire A.principal B.principal g} : Net G) + C)) ≤ 2)
    (e : ({.cell A, .cell B, wire A.principal B.principal g} : Net G) + C =
      {.cell A', .cell B', wire A'.principal B'.principal g'} + C')
    {i} (h : i ∈ ({.cell A, .cell B, wire A.principal B.principal g} : Net G))
    (h' : i ∈ ({.cell A', .cell B', wire A'.principal B'.principal g'} : Net G)) :
    ({.cell A, .cell B, wire A.principal B.principal g} : Net G) =
      {.cell A', .cell B', wire A'.principal B'.principal g'} ∧ meet A B g = meet A' B' g' := by
  have ne := meet_ne lin
  have inS : ∀ j ∈ ({.cell A', .cell B', wire A'.principal B'.principal g'} : Net G),
      j ∈ ({.cell A, .cell B, wire A.principal B.principal g} : Net G) + C := fun j hj => by
    rw [e]; exact mem_add.2 (.inl hj)
  have fA : ∀ j ∈ ({.cell A', .cell B', wire A'.principal B'.principal g'} : Net G),
      A.principal ∈ j.names → j ∈ ({.cell A, .cell B, wire A.principal B.principal g} : Net G) :=
    fun j hj hn => full lin (meet_left A B g) (inS j hj) hn
  have fB : ∀ j ∈ ({.cell A', .cell B', wire A'.principal B'.principal g'} : Net G),
      B.principal ∈ j.names → j ∈ ({.cell A, .cell B, wire A.principal B.principal g} : Net G) :=
    fun j hj hn => full lin (meet_right A B g) (inS j hj) hn
  -- the wires agree
  have hw : (wire A'.principal B'.principal g' : Item G) = wire A.principal B.principal g := by
    have key : (wire A'.principal B'.principal g' : Item G) ∈
        ({.cell A, .cell B, wire A.principal B.principal g} : Net G) := by
      simp only [insert_eq_cons, mem_cons, mem_singleton] at h h'
      rcases h with rfl | rfl | rfl
      · refine fA _ (by simp) ?_
        rcases h' with h' | h' | h'
        · cases h'; simp
        · cases h'; simp
        · exact absurd h' (cell_ne_wire _ _ _ _)
      · refine fB _ (by simp) ?_
        rcases h' with h' | h' | h'
        · cases h'; simp
        · cases h'; simp
        · exact absurd h' (cell_ne_wire _ _ _ _)
      · rcases h' with h' | h' | h'
        · exact absurd h'.symm (cell_ne_wire _ _ _ _)
        · exact absurd h'.symm (cell_ne_wire _ _ _ _)
        · rw [← h']; simp
    simp only [insert_eq_cons, mem_cons, mem_singleton] at key
    rcases key with k | k | k
    · exact absurd k.symm (cell_ne_wire _ _ _ _)
    · exact absurd k.symm (cell_ne_wire _ _ _ _)
    · exact k
  have pick : ∀ X : Cell, (Item.cell X : Item G) ∈
      ({.cell A, .cell B, wire A.principal B.principal g} : Net G) → X = A ∨ X = B := by
    intro X hX
    simp only [insert_eq_cons, mem_cons, mem_singleton, Item.cell.injEq] at hX
    rcases hX with k | k | k
    · exact .inl k
    · exact .inr k
    · exact absurd k (cell_ne_wire _ _ _ _)
  have isA : ∀ X : Cell, (Item.cell X : Item G) ∈
      ({.cell A', .cell B', wire A'.principal B'.principal g'} : Net G) →
      X.principal = A.principal → X = A := by
    intro X hX hp
    rcases pick X (fA _ hX (by rw [names_cell, ← hp]; exact X.principal_mem)) with k | k
    · exact k
    · subst k; exact absurd hp.symm ne
  have isB : ∀ X : Cell, (Item.cell X : Item G) ∈
      ({.cell A', .cell B', wire A'.principal B'.principal g'} : Net G) →
      X.principal = B.principal → X = B := by
    intro X hX hp
    rcases pick X (fB _ hX (by rw [names_cell, ← hp]; exact X.principal_mem)) with k | k
    · subst k; exact absurd hp ne
    · exact k
  rcases wire_eq hw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have a := isA A' (by simp) h1
    have b := isB B' (by simp) h2
    subst a b h3; exact ⟨rfl, rfl⟩
  · have a := isB A' (by simp) h1
    have b := isA B' (by simp) h2
    subst a b h3
    refine ⟨?_, (meet_symm _ _ _).symm⟩
    rw [← wire_flip]; exact cons_swap _ _ _

theorem meet_fuse {A B : Cell} {g : G} {x y z : Name} {g' h' : G} {C : Net G}
    (lin : ∀ n, count n (names (({wire x y g', wire y z h'} : Net G) + C)) ≤ 2)
    (hx : x ≠ y) (hz : z ≠ y)
    (hA : Item.cell A ∈ ({wire x y g', wire y z h'} : Net G) + C)
    (hB : Item.cell B ∈ ({wire x y g', wire y z h'} : Net G) + C)
    {i} (h : i ∈ ({.cell A, .cell B, wire A.principal B.principal g} : Net G))
    (hi : i ∈ ({wire x y g', wire y z h'} : Net G)) : False := by
  obtain ⟨a, b, m, n, rfl, -, -, -, -⟩ := fuse_at hx hz hi
  have noCell : ∀ X : Cell, (Item.cell X : Item G) ∉ ({wire x y g', wire y z h'} : Net G) := by
    intro X hX
    simp only [insert_eq_cons, mem_cons, mem_singleton] at hX
    rcases hX with k | k <;> exact cell_ne_wire _ _ _ _ k
  have bad : ∀ X : Cell, Item.cell X ∈ ({wire x y g', wire y z h'} : Net G) + C →
      X.principal = y → False := fun X hX hp =>
    noCell X (full lin (fuse_two x y z g' h') hX (by rw [names_cell, ← hp]; exact X.principal_mem))
  simp only [insert_eq_cons, mem_cons, mem_singleton] at h
  rcases h with k | k | k
  · exact cell_ne_wire _ _ _ _ k.symm
  · exact cell_ne_wire _ _ _ _ k.symm
  · rcases wire_eq k with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · exact bad B hB h2.symm
    · exact bad A hA h2.symm

theorem fuse_fuse {x y z x' y' z' : Name} {g h g' h' : G} {C C' : Net G}
    (lin : ∀ n, count n (names (({wire x y g, wire y z h} : Net G) + C)) ≤ 2)
    (e : ({wire x y g, wire y z h} : Net G) + C = {wire x' y' g', wire y' z' h'} + C')
    (hx : x ≠ y) (hz : z ≠ y) (hx' : x' ≠ y') (hz' : z' ≠ y')
    {i} (hi : i ∈ ({wire x y g, wire y z h} : Net G))
    (hi' : i ∈ ({wire x' y' g', wire y' z' h'} : Net G)) :
    (({wire x y g, wire y z h} : Net G) = {wire x' y' g', wire y' z' h'} ∧
      out x z (g * h) = out x' z' (g' * h')) ∨
    ∃ u, Step ({out x z (g * h)} + C) u ∧ Step ({out x' z' (g' * h')} + C') u := by
  classical
  have f1 := fuse_two x y z g h
  have f2 := fuse_two x' y' z' g' h'
  obtain ⟨a, b, m, n, rfl, e1, o1, ha, hb⟩ := fuse_at hx hz hi
  obtain ⟨a', b', m', n', ew, e2, o2, ha', hb'⟩ := fuse_at hx' hz' hi'
  rw [e1, e2, o1, o2]
  rw [e1] at e lin f1
  rw [e2] at e f2
  clear hi hi' e1 e2 o1 o2 hx hz hx' hz'
  have lin' := lin
  rw [e] at lin'
  have e' : wire y b n ::ₘ C = wire y' b' n' ::ₘ C' := by
    have : wire a y m ::ₘ (wire y b n ::ₘ C) = wire a y m ::ₘ (wire y' b' n' ::ₘ C') := by
      simpa [insert_eq_cons, cons_add] using e
    exact (cons_inj_right _).1 this
  rcases wire_eq ew with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- same joining name: same step
    subst h1 h2 h3
    left
    have k : wire y b' n' = (wire y b n : Item G) := by
      have k1 : wire y b' n' ∈ ({wire a y m, wire y b n} : Net G) :=
        full lin f1 (by rw [e]; simp) (by simp)
      have k2 : wire y b n ∈ ({wire a y m, wire y b' n'} : Net G) :=
        full lin' f2 (by rw [← e]; simp) (by simp)
      simp only [insert_eq_cons, mem_cons, mem_singleton] at k1 k2
      rcases k1 with k1 | k1
      · rcases k2 with k2 | k2
        · rw [k1, k2]
        · exact k2.symm
      · exact k1
    rcases wire_eq k with ⟨-, h2, h3⟩ | ⟨h1, -, -⟩
    · subst h2 h3; exact ⟨rfl, rfl⟩
    · exact absurd h1.symm hb
  · -- neighbouring joining names `y` and `a`, sharing the middle wire
    subst h1 h2 h3
    by_cases hc : wire y b n = (wire a b' n' : Item G)
    · -- two wires form a circle
      rcases wire_eq hc with ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩
      · exact absurd h1.symm ha
      · subst h1 h2 h3
        left
        refine ⟨by rw [hc], ?_⟩
        simp only [out, ite_true]
        rw [← σ_mul, loop_σ, loop_comm]
    · right
      have m1 : wire a b' n' ∈ C := by
        have : wire a b' n' ∈ wire y b n ::ₘ C := by rw [e']; simp
        exact (mem_cons.1 this).resolve_left (fun q => hc q.symm)
      obtain ⟨D, rfl⟩ := exists_cons_of_mem m1
      have eC : C' = wire y b n ::ₘ D := by
        rw [cons_swap] at e'; exact ((cons_inj_right _).1 e').symm
      subst eC
      have n1 : b ≠ a := by
        rintro rfl
        have := lin b
        simp [insert_eq_cons, count_cons, ha] at this
        try omega
      have n2 : b' ≠ y := by
        rintro rfl
        have := lin b'
        simp [insert_eq_cons, count_cons, ha] at this
        try omega
      refine ⟨{out b b' (σ (σ m' * n) * n')} + D, ?_, ?_⟩
      · refine ⟨_, _, D, .fuse b a b' (σ (σ m' * n)) n' n1 hb', ?_, rfl⟩
        rw [← wire_flip]
        simp only [out, ite_eq_right n1.symm, insert_eq_cons, cons_add, singleton_add]
        try exact cons_swap _ _ _
      · refine ⟨_, _, D, .fuse b y b' (σ n) (m' * n') hb n2, ?_, ?_⟩
        · rw [← wire_flip]
          simp only [out, ite_eq_right n2.symm, insert_eq_cons, cons_add, singleton_add]
          exact cons_swap _ _ _
        · rw [σ_mul, σ_σ, mul_assoc]

/-- **Uniform confluence.** -/
theorem diamond {s t₁ t₂ : Net G} (wf : WF s) (h₁ : Step s t₁) (h₂ : Step s t₂) :
    t₁ = t₂ ∨ ∃ u, Step t₁ u ∧ Step t₂ u := by
  classical
  obtain ⟨L₁, R₁, C₁, r₁, rfl, rfl⟩ := h₁
  obtain ⟨L₂, R₂, C₂, r₂, e, rfl⟩ := h₂
  by_cases hd : Disjoint L₁ L₂
  · right
    have hle : L₁ ≤ C₂ := by
      rw [le_iff_count]; intro i
      by_cases hi : i ∈ L₁
      · have h0 : count i L₂ = 0 := count_eq_zero.2 (disjoint_left.1 hd hi)
        have := congrArg (count i) e
        simp only [count_add] at this; omega
      · simp [count_eq_zero.2 hi]
    obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 hle
    have : C₁ = L₂ + D := by
      rw [← add_assoc, add_comm L₂, add_assoc] at e; exact add_left_cancel e
    subst this
    exact ⟨R₁ + (R₂ + D), ⟨L₂, R₂, R₁ + D, r₂, by abel, by abel⟩, ⟨L₁, R₁, R₂ + D, r₁, by abel, by abel⟩⟩
  · obtain ⟨i, hi, hi'⟩ : ∃ i, i ∈ L₁ ∧ i ∈ L₂ := by
      by_contra hn; push Not at hn; exact hd (disjoint_left.2 (fun {i} a => hn i a))
    have lin := wf.linear
    have lin' := lin
    rw [e] at lin'
    have same : L₁ = L₂ ∧ R₁ = R₂ → R₁ + C₁ = R₂ + C₂ := by
      rintro ⟨rfl, rfl⟩; rw [add_left_cancel e]
    cases r₁ with
    | meet A B g =>
      cases r₂ with
      | meet A' B' g' => exact .inl (same (meet_meet lin e hi hi'))
      | fuse x y z g' h' hx hz =>
        exact (meet_fuse lin' hx hz (by rw [← e]; simp) (by rw [← e]; simp) hi hi').elim
    | fuse x y z g h hx hz =>
      cases r₂ with
      | meet A' B' g' =>
        exact (meet_fuse lin hx hz (by rw [e]; simp) (by rw [e]; simp) hi' hi).elim
      | fuse x' y' z' g' h' hx' hz' =>
        rcases fuse_fuse lin e hx hz hx' hz' hi hi' with ⟨k1, k2⟩ | k
        · exact .inl (same ⟨k1, by rw [k2]⟩)
        · exact .inr k

/-! ## Well-formedness is preserved -/

theorem count_commute_old {p a b q c d x : Name} {g : G} (h : ∀ k, x ≠ .new p q k) :
    count x (names (commute p a b q c d g)) = count x ({a, b, c, d} : Multiset Name) := by
  simp [commute, Cell.names, count_cons, count_singleton, h]
  omega

theorem count_commute_new {p a b q c d : Name} {g : G} {k}
    (h : ∀ y ∈ ({a, b, c, d} : Multiset Name), y ≠ .new p q k) :
    count (Name.new p q k) (names (commute p a b q c d g)) = 2 := by
  have ha := (h a (by simp)).symm
  have hb := (h b (by simp)).symm
  have hc := (h c (by simp)).symm
  have hd := (h d (by simp)).symm
  fin_cases k <;> simp_all [commute, Cell.names, count_cons, count_singleton]

/-- What a rule does to names: either nothing new, or fresh names below two
consumed ones. -/
theorem rule_names {L R : Net G} (r : Rule L R) :
    (∀ x, count x (names R) ≤ count x (names L)) ∨
    ∃ p a b q c d g, R = commute p a b q c d g ∧
      ∀ x, count x (names L) = count x ({p, p, q, q, a, b, c, d} : Multiset Name) := by
  cases r with
  | fuse x y z g h hx hz =>
    left; intro n
    unfold out; split <;> simp [count_cons, count_singleton] <;> omega
  | meet A B g =>
    rcases A with p | ⟨_ | _, p, a, b⟩ <;> rcases B with q | ⟨_ | _, q, c, d⟩
    case tri.false.tri.true =>
      right
      exact ⟨q, c, d, p, a, b, σ g, rfl, fun x => by
        simp [Cell.names, Cell.principal, count_cons, count_singleton]; omega⟩
    case tri.true.tri.false =>
      right
      exact ⟨p, a, b, q, c, d, g, rfl, fun x => by
        simp [Cell.names, Cell.principal, count_cons, count_singleton]; omega⟩
    all_goals
      left; intro n
      simp [meet, Cell.names, Cell.principal, count_cons, count_singleton] <;> omega

theorem WF.step {s t : Net G} (wf : WF s) (h : Step s t) : WF t := by
  obtain ⟨L, R, C, r, rfl, rfl⟩ := h
  have lin := wf.linear
  have fr := wf.fresh
  simp only [names_add, count_add] at lin
  rcases rule_names r with hc | ⟨p, a, b, q, c, d, g, rfl, hc⟩
  · have sub : ∀ x ∈ names (R + C), x ∈ names (L + C) := by
      intro x hx
      rw [← one_le_count_iff_mem] at hx ⊢
      have := hc x
      simp only [names_add, count_add] at hx ⊢; omega
    refine ⟨fun x => ?_, fun x hx y hy => fr x (sub x hx) y (sub y hy)⟩
    have h1 := hc x; have h2 := lin x
    simp only [names_add, count_add]; omega
  · have inL : ∀ x, x ∈ ({p, p, q, q, a, b, c, d} : Multiset Name) → x ∈ names (L + C) := by
      intro x hx
      rw [names_add, mem_add]; left
      rw [← one_le_count_iff_mem, hc, one_le_count_iff_mem]; exact hx
    have hp : p ∈ names (L + C) := inL p (by simp)
    have hq : q ∈ names (L + C) := inL q (by simp)
    -- old names of `t` are names of `s` other than `p` and `q`
    have old : ∀ x, (∀ k, x ≠ .new p q k) → x ∈ names (commute p a b q c d g + C) →
        x ∈ names (L + C) ∧ x ≠ p ∧ x ≠ q := by
      intro x hk hx
      have h1 := lin x
      rw [← one_le_count_iff_mem] at hx ⊢
      rw [names_add, count_add, count_commute_old hk] at hx
      rw [names_add, count_add]
      rw [hc] at h1 ⊢
      simp only [insert_eq_cons, count_cons, count_singleton] at h1 hx ⊢
      refine ⟨by omega, ?_, ?_⟩
      · rintro rfl; simp only [ite_true] at h1; omega
      · rintro rfl; simp only [ite_true] at h1; omega
    have newNot : ∀ k, Name.new p q k ∉ names (L + C) := fun k hk => fr p hp _ hk (.left _ _ _)
    constructor
    · intro x
      rw [names_add, count_add]
      by_cases hk : ∃ k, x = .new p q k
      · obtain ⟨k, rfl⟩ := hk
        have h0 : count (Name.new p q k) (names C) = 0 := count_eq_zero.2 fun h =>
          newNot k (by rw [names_add]; exact mem_add.2 (.inr h))
        rw [h0, count_commute_new]
        rintro y hy rfl
        refine newNot k (inL _ ?_)
        simp only [insert_eq_cons, mem_cons, mem_singleton] at hy ⊢
        tauto
      · push Not at hk
        have h1 := lin x
        rw [hc] at h1
        rw [count_commute_old hk]
        simp only [insert_eq_cons, count_cons, count_singleton] at h1 ⊢
        omega
    · intro x hx y hy hs
      by_cases hkx : ∃ k, x = .new p q k
      · obtain ⟨k, rfl⟩ := hkx
        by_cases hky : ∃ k, y = .new p q k
        · obtain ⟨l, rfl⟩ := hky
          have loop : Sub p p → False := fun h => absurd h.size (lt_irrefl _)
          have loop' : Sub q q → False := fun h => absurd h.size (lt_irrefl _)
          rcases Sub.new_iff.1 hs with e | e | e | e
          · exact loop (by simpa [e] using Sub.left p q k)
          · exact loop' (by simpa [e] using Sub.right p q k)
          · exact loop ((Sub.left p q k).trans e)
          · exact loop' ((Sub.right p q k).trans e)
        · push Not at hky
          exact fr p hp y (old y hky hy).1 ((Sub.left p q k).trans hs)
      · push Not at hkx
        obtain ⟨hx1, hx2, hx3⟩ := old x hkx hx
        by_cases hky : ∃ k, y = .new p q k
        · obtain ⟨l, rfl⟩ := hky
          rcases Sub.new_iff.1 hs with k | k | k | k
          · exact hx2 k
          · exact hx3 k
          · exact fr x hx1 p hp k
          · exact fr x hx1 q hq k
        · push Not at hky
          exact fr x hx1 y (old y hky hy).1 hs

/-! ## Consequences, through CSLib -/

/-- Steps between well-formed nets. -/
def WStep (s t : {s : Net G // WF s}) : Prop := Step s.1 t.1

theorem wstep_stronglyConfluent : StronglyConfluent (WStep (G := G)) := by
  intro x y₁ y₂ h₁ h₂
  rcases diamond x.2 h₁ h₂ with h | ⟨u, hu₁, hu₂⟩
  · obtain rfl : y₁ = y₂ := Subtype.ext h
    exact ⟨y₁, .refl, .refl⟩
  · exact ⟨⟨u, y₁.2.step hu₁⟩, .single hu₁, .single hu₂⟩

theorem wstep_confluent : Confluent (WStep (G := G)) :=
  StronglyConfluent.to_confluent wstep_stronglyConfluent

theorem lift {s t : Net G} (wf : WF s) (h : ReflTransGen Step s t) :
    ∃ wt : WF t, ReflTransGen WStep ⟨s, wf⟩ ⟨t, wt⟩ := by
  induction h with
  | refl => exact ⟨wf, .refl⟩
  | tail _ h ih =>
    obtain ⟨w, p⟩ := ih
    exact ⟨w.step h, p.tail h⟩

theorem confluent {s t₁ t₂ : Net G} (wf : WF s) (h₁ : ReflTransGen Step s t₁)
    (h₂ : ReflTransGen Step s t₂) : ∃ u, ReflTransGen Step t₁ u ∧ ReflTransGen Step t₂ u := by
  obtain ⟨_, p₁⟩ := lift wf h₁
  obtain ⟨_, p₂⟩ := lift wf h₂
  obtain ⟨u, q₁, q₂⟩ := wstep_confluent p₁ p₂
  exact ⟨u.1, ReflTransGen.lift Subtype.val (fun _ _ h => h) _ _ q₁,
    ReflTransGen.lift Subtype.val (fun _ _ h => h) _ _ q₂⟩

/-- If one strategy reaches a normal form in `n` steps, every reduction has at
most `n` steps and can be completed to that normal form in exactly `n`. -/
theorem uniform {n : ℕ} {s t : Net G} (wf : WF s) (h : RelatesInSteps Step s t n)
    (hn : Normal Step t) : ∀ {m u}, RelatesInSteps Step s u m →
    m ≤ n ∧ RelatesInSteps Step u t (n - m) := by
  induction n generalizing s with
  | zero =>
    obtain rfl := h.zero
    intro m u hu
    cases m with
    | zero => obtain rfl := hu.zero; exact ⟨le_rfl, .refl _⟩
    | succ m => obtain ⟨v, hv, _⟩ := hu.succ'; exact absurd ⟨v, hv⟩ hn
  | succ n ih =>
    obtain ⟨a, ha, hat⟩ := h.succ'
    -- the first step of any other reduction also leads to `t`, in `n` steps
    have first : ∀ b, Step s b → RelatesInSteps Step b t n := by
      intro b hb
      rcases diamond wf ha hb with rfl | ⟨c, hac, hbc⟩
      · exact hat
      · obtain ⟨k1, k2⟩ := ih (wf.step ha) hat (.single hac)
        have := RelatesInSteps.head _ _ _ _ hbc k2
        rwa [Nat.sub_add_cancel k1] at this
    intro m u hu
    cases m with
    | zero => obtain rfl := hu.zero; exact ⟨Nat.zero_le _, h⟩
    | succ m =>
      obtain ⟨b, hb, hbu⟩ := hu.succ'
      obtain ⟨k1, k2⟩ := ih (wf.step hb) (first b hb) hbu
      exact ⟨by omega, by rwa [Nat.add_sub_add_right]⟩

/-- Normal forms are unique, and so is the number of steps to reach them. -/
theorem normal_unique {n m : ℕ} {s t u : Net G} (wf : WF s) (h : RelatesInSteps Step s t n)
    (hn : Normal Step t) (h' : RelatesInSteps Step s u m) (hn' : Normal Step u) : t = u ∧ n = m := by
  obtain ⟨k1, k2⟩ := uniform wf h hn h'
  obtain ⟨k3, -⟩ := uniform wf h' hn' h
  have e : n = m := le_antisymm k3 k1
  subst e
  rw [Nat.sub_self] at k2
  exact ⟨k2.zero.symm, rfl⟩

end Tits
