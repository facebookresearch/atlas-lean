/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Artinian.UnipotentRetraction
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.Finite.Basic

/-!
The unipotent part of a unit of a finite commutative algebra over a perfect field: its image, its
value at a scalar times a unit congruent to one modulo nilpotents, a value in the rational dual
numbers, and the case of prime fields.
-/

set_option autoImplicit false

open DualNumber

namespace MathlibExtTest.UnipotentRetraction

variable {F A : Type*} [Field F] [PerfectField F] [CommRing A] [Algebra F A] [Module.Finite F A]

-- The image consists of the units `u` with `u - 1` nilpotent.
example : ∃ π : Aˣ →* Aˣ, ∀ u : Aˣ, u ∈ π.range ↔ IsNilpotent ((u : A) - 1) := by
  obtain ⟨π, h₁, h₂, -⟩ := Algebra.exists_unipotent_retraction F A
  exact ⟨π, fun u ↦ ⟨by rintro ⟨v, rfl⟩; exact h₁ v, fun hu ↦ ⟨u, h₂ u hu⟩⟩⟩

variable (F A) in
/-- A nonzero scalar times a unit `v` with `v - 1` nilpotent has unipotent part `v`. -/
theorem exists_apply_scalar_mul : ∃ π : Aˣ →* Aˣ, ∀ (c : Fˣ) (v : Aˣ),
    IsNilpotent ((v : A) - 1) → π (Units.map (algebraMap F A) c * v) = v := by
  obtain ⟨π, -, h₂, h₃⟩ := Algebra.exists_unipotent_retraction F A
  refine ⟨π, fun c v hv ↦ ?_⟩
  rw [map_mul, h₂ v hv, h₃ _ (Polynomial.X - Polynomial.C (c : F)) Polynomial.separable_X_sub_C
    (by simp), one_mul]

-- In the rational dual numbers, the unipotent part of `2 + 2ε` is `1 + ε`.
example : ∃ π : ℚ[ε]ˣ →* ℚ[ε]ˣ, ∀ u v : ℚ[ε]ˣ,
    (u : ℚ[ε]) = 2 + 2 * ε → (v : ℚ[ε]) = 1 + ε → π u = v := by
  have : Module.Finite ℚ ℚ[ε] := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
  obtain ⟨π, hπ⟩ := exists_apply_scalar_mul ℚ ℚ[ε]
  refine ⟨π, fun u v hu hv ↦ ?_⟩
  have h2 : algebraMap ℚ ℚ[ε] 2 = 2 := map_ofNat _ 2
  have h : u = Units.map (algebraMap ℚ ℚ[ε]) (Units.mk0 (2 : ℚ) two_ne_zero) * v := by
    ext1
    simp [hu, hv, h2, mul_add]
  rw [h]
  exact hπ _ v ⟨2, by rw [hv, add_sub_cancel_left, pow_two, eps_mul_eps]⟩

-- Over the field itself, every unit is a scalar and the unipotent part is trivial.
example : ∃ π : Fˣ →* Fˣ, (∀ u : Fˣ, IsNilpotent ((u : F) - 1) → π u = u) ∧ ∀ u, π u = 1 := by
  obtain ⟨π, -, h₂, h₃⟩ := Algebra.exists_unipotent_retraction F F
  exact ⟨π, h₂, fun u ↦ h₃ u (Polynomial.X - Polynomial.C (u : F)) Polynomial.separable_X_sub_C
    (by simp)⟩

-- Prime fields are perfect: the characteristic may be positive.
example (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    [Module.Finite (ZMod p) B] :
    ∃ π : Bˣ →* Bˣ, ∀ u : Bˣ, u ∈ π.range ↔ IsNilpotent ((u : B) - 1) := by
  obtain ⟨π, h₁, h₂, -⟩ := Algebra.exists_unipotent_retraction (ZMod p) B
  exact ⟨π, fun u ↦ ⟨by rintro ⟨v, rfl⟩; exact h₁ v, fun hu ↦ ⟨u, h₂ u hu⟩⟩⟩

end MathlibExtTest.UnipotentRetraction
