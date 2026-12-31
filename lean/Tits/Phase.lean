import Tits.Net
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Units
import Mathlib.Data.ZMod.Units

/-! # The label group `μ_N ⋊ Gal`

`⟨r, u⟩` is the map `x ↦ r + u x` on `ℤ/N ≅ μ_N`. Adding a fixed basepoint gives
the action on the pointed set `F₁ᴺ = μ_N ∪ {0}`. -/

namespace Tits

@[ext] structure Phase (N : ℕ) where
  rot : ZMod N
  gal : (ZMod N)ˣ
  deriving DecidableEq

namespace Phase
variable {N : ℕ}

instance : Mul (Phase N) := ⟨fun g h => ⟨g.rot + g.gal * h.rot, g.gal * h.gal⟩⟩
instance : One (Phase N) := ⟨⟨0, 1⟩⟩
instance : Inv (Phase N) := ⟨fun g => ⟨-(↑g.gal⁻¹ * g.rot), g.gal⁻¹⟩⟩
@[simp] theorem mul_rot (g h : Phase N) : (g * h).rot = g.rot + g.gal * h.rot := rfl
@[simp] theorem mul_gal (g h : Phase N) : (g * h).gal = g.gal * h.gal := rfl
@[simp] theorem one_rot : (1 : Phase N).rot = 0 := rfl
@[simp] theorem one_gal : (1 : Phase N).gal = 1 := rfl
@[simp] theorem inv_rot (g : Phase N) : g⁻¹.rot = -(↑g.gal⁻¹ * g.rot) := rfl
@[simp] theorem inv_gal (g : Phase N) : g⁻¹.gal = g.gal⁻¹ := rfl

instance : Group (Phase N) where
  mul_assoc a b c := by ext <;> simp [mul_add, mul_assoc, add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- The label read backwards. -/
def rev (g : Phase N) : Phase N := ⟨↑g.gal⁻¹ * g.rot, g.gal⁻¹⟩
@[simp] theorem rev_rot (g : Phase N) : (rev g).rot = ↑g.gal⁻¹ * g.rot := rfl
@[simp] theorem rev_gal (g : Phase N) : (rev g).gal = g.gal⁻¹ := rfl

instance : Dual (Phase N) where
  σ := rev
  σ_σ g := by ext <;> simp
  σ_mul g h := by
    ext
    · simp only [rev_rot, rev_gal, mul_rot, mul_gal, mul_inv, Units.val_mul, mul_add]
      rw [add_comm, mul_comm (↑g.gal⁻¹ : ZMod N) ↑h.gal⁻¹, mul_assoc, mul_assoc,
        Units.inv_mul_cancel_left]
    · simp [mul_comm]
theorem σ_def (g : Phase N) : σ g = rev g := rfl

/-- The rotation `R(r/N)`. -/
def R (r : ZMod N) : Phase N := ⟨r, 1⟩
/-- The Galois automorphism `ζ ↦ ζᵘ`. -/
def Gal (u : (ZMod N)ˣ) : Phase N := ⟨0, u⟩

/-- Phase fusion. -/
theorem R_mul_R (a b : ZMod N) : R a * R b = R (a + b) := by ext <;> simp [R]
/-- The Galois action. The automorphism survives instead of being used up. -/
theorem Gal_mul_R (u : (ZMod N)ˣ) (r : ZMod N) : Gal u * R r = R ((u : ZMod N) * r) * Gal u := by
  ext <;> simp [R, Gal]
theorem Gal_mul_Gal (u v : (ZMod N)ˣ) : Gal u * Gal v = Gal (u * v) := by ext <;> simp [Gal]
/-- A rotation reads the same in both directions. -/
theorem σ_R (r : ZMod N) : σ (R r) = R r := by ext <;> simp [σ_def, R]
theorem σ_Gal (u : (ZMod N)ˣ) : σ (Gal u) = Gal u⁻¹ := by ext <;> simp [σ_def, Gal]

/-- `σ` is inversion followed by conjugation with `-1`, i.e. complex conjugation. -/
theorem σ_eq (g : Phase N) : σ g = Gal (-1) * g⁻¹ * (Gal (-1))⁻¹ := by
  ext <;> simp [σ_def, Gal]

/-- Action on the pointed set `μ_N ∪ {0}`. -/
def act (g : Phase N) (x : Option (ZMod N)) : Option (ZMod N) := x.map (fun t => g.rot + g.gal * t)

theorem act_zero (g : Phase N) : act g none = none := rfl
theorem act_mul (g h : Phase N) (x) : act (g * h) x = act g (act h x) := by
  cases x with
  | none => rfl
  | some t => simp [act, mul_add, mul_assoc, add_assoc]
theorem act_faithful {g h : Phase N} (H : ∀ x, act g x = act h x) : g = h := by
  have h0 := H (some (0 : ZMod N))
  have h1 := H (some (1 : ZMod N))
  simp only [act, Option.map_some, Option.some.injEq, mul_zero, add_zero, mul_one] at h0 h1
  ext
  · exact h0
  · rw [h0] at h1; exact add_left_cancel h1

end Phase

/-- Why `Galois(2)` is rejected on `μ₆`: it identifies distinct roots of unity. -/
theorem two_not_galois_six : ¬ Function.Injective (fun x : ZMod 6 => 2 * x) := by decide

end Tits
