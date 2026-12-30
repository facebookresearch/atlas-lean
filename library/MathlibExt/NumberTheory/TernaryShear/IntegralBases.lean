/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.UnipotentCoordinates

/-!
# Integral coordinates and changes of basis

An integral change of basis acts on the right of a real frame. Its inverse
again has integral entries, and the absolute determinant is unchanged.
-/

@[expose] public noncomputable section

open Matrix Filter Topology Set

namespace MathlibExt.NumberTheory.TernaryShear

/-- Integral ternary columns. -/
abbrev IVec := Fin 3 → ℤ

/-- Integral ternary matrices. -/
abbrev IMat := Matrix (Fin 3) (Fin 3) ℤ

/-- Invertible changes of integral basis. -/
abbrev Change := IMatˣ

/-- Include an integral column into real space. -/
def embed (n : IVec) : Vec := fun i => n i

/-- Include an integral matrix into the real matrices. -/
def over : IMat →+* Mat := (Int.castRingHom ℝ).mapMatrix

/-- Real action of integral changes of basis. -/
def basis : Change →* Mat := over.toMonoidHom.comp (Units.coeHom _)

/-- The zero integral column maps to the zero real column. -/
@[simp] theorem embed_zero : embed 0 = 0 := by
  ext i
  simp [embed]

/-- An integral column maps to the zero real column if and only if it is zero. -/
@[simp] theorem embed_eq_zero {n : IVec} : embed n = 0 ↔ n = 0 := by
  simp [funext_iff, embed]

/-- The real image of a difference of integral columns is the difference of their real images. -/
theorem embed_sub (x y : IVec) : embed (x - y) = embed x - embed y := by
  ext i
  simp [embed]

/-- Compatibility of integral matrix action with real coordinates, by
`RingHom.map_mulVec`. -/
theorem embed_mul (A : IMat) (n : IVec) : embed (A *ᵥ n) = over A *ᵥ embed n :=
  funext ((Int.castRingHom ℝ).map_mulVec A n)

/-- Real determinant of an integral matrix, by `RingHom.map_det`. -/
theorem det_over (A : IMat) : (over A).det = A.det :=
  ((Int.castRingHom ℝ).map_det A).symm

/-- The entrywise inclusion of integral matrices is injective by
`Matrix.map_injective` and injectivity of the integer cast. -/
theorem over_injective : Function.Injective over :=
  Matrix.map_injective (Int.cast_injective (α := ℝ))

/-- Unimodularity over the reals follows from `Matrix.isUnit_iff_isUnit_det`
and `Int.isUnit_iff_abs_eq` applied over the integers. -/
@[simp] theorem det_basis (γ : Change) : |(basis γ).det| = 1 := by
  change |(over γ.val).det| = 1
  rw [det_over, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp
    ((Matrix.isUnit_iff_isUnit_det γ.val).mp γ.isUnit), Int.cast_one]

/-- For an integral change of basis `γ`, the real matrix of `γ⁻¹` is a left inverse of the real
matrix of `γ`. -/
@[simp] theorem basis_inv_mul (γ : Change) : basis γ⁻¹ * basis γ = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- For an integral change of basis `γ`, the real matrix of `γ⁻¹` is a right inverse of the real
matrix of `γ`. -/
@[simp] theorem basis_mul_inv (γ : Change) : basis γ * basis γ⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- Real inversion of a change of basis agrees with integral inversion,
by `Matrix.inv_eq_left_inv`. -/
theorem inv_basis (γ : Change) : (basis γ)⁻¹ = basis γ⁻¹ :=
  Matrix.inv_eq_left_inv (basis_inv_mul γ)

/-- A change of integral basis has invertible real determinant, by
`Matrix.isUnit_iff_isUnit_det`. -/
theorem basis_unit (γ : Change) : IsUnit (basis γ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (γ.isUnit.map over)

/-- An integral basis change preserves nonzero columns by
`Matrix.mulVec_injective_of_isUnit`. -/
theorem change_ne_zero (γ : Change) {n : IVec} (hn : n ≠ 0) : γ.val *ᵥ n ≠ 0 := by
  intro h
  exact hn (Matrix.mulVec_injective_of_isUnit γ.isUnit (h.trans (mulVec_zero _).symm))

/-- Only finitely many integral changes of basis can lie in a fixed compact
set of real matrices, by `Int.isClosedEmbedding_coe_real` and
`Topology.IsClosedEmbedding.matrix_map`. -/
theorem finite_changes {K : Set Mat} (hk : IsCompact K) : (basis ⁻¹' K).Finite := by
  have he : IsClosedEmbedding over := Int.isClosedEmbedding_coe_real.matrix_map
  have h := (he.isCompact_preimage hk).finite_of_discrete
  exact h.preimage (f := Units.val) Units.val_injective.injOn

end MathlibExt.NumberTheory.TernaryShear
