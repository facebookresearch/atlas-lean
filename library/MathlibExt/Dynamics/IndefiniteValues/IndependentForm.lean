/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.OrbitClosure
import Mathlib.Tactic.Linarith

/-!
# A second form from rational linearity

An entrywise rational-linear operation commutes with integral congruence.
When applied to the Gram matrix of an invertible frame, a nonproportional
image gives a second form on the standard space. In this frame it vanishes
on every integer null vector of the original form and inherits every
determinant-one integral symmetry of that form.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- An entrywise rational-linear operation sends `A` to a matrix outside its
real span. -/
def IndependentImage (A : M3) : Prop :=
  ∃ L : ℝ →ₗ[ℚ] ℝ, ∀ c : ℝ, A.map L ≠ c • A

/-- Rational-linear maps commute with multiplication by an integer
by `map_zsmul`. -/
private theorem map_integer_mul (L : ℝ →ₗ[ℚ] ℝ) (m : ℤ) (x : ℝ) :
    L (m * x) = m * L x := by
  simpa only [zsmul_eq_mul] using map_zsmul L m x

/-- Entrywise rational-linear maps commute with evaluation on integer
columns, by additivity and `map_zsmul`. -/
theorem map_integer_value (L : ℝ →ₗ[ℚ] ℝ) (A : M3) (z : Z3) :
    quadForm (A.map L) (realCol z) = L (quadForm A (realCol z)) := by
  unfold quadForm dotProduct Matrix.mulVec
  simp only [realCol, dotProduct, map_sum, map_integer_mul, Matrix.map_apply]
  congr 1
  ext i
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_comm (A i j), map_integer_mul]

private theorem map_integral_pull (L : ℝ →ₗ[ℚ] ℝ) (A : M3) {g : M3} (hg : Change g) :
    (pull A g).map L = pull (A.map L) g := by
  obtain ⟨a, -, rfl⟩ := hg
  ext i j
  simp only [pull, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    RingHom.mapMatrix_apply, Int.coe_castRingHom, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm _ (a k j : ℝ), map_integer_mul, mul_comm]
  simp only [map_sum, map_integer_mul]

/-- An independent image persists under an integral change of frame. -/
theorem IndependentImage.change {A γ : M3} (h : IndependentImage A) (hγ : Change γ) :
    IndependentImage (pull A γ) := by
  obtain ⟨L, hl⟩ := h
  refine ⟨L, fun c he => hl c ?_⟩
  rw [map_integral_pull _ _ hγ] at he
  have hd : γ.det ≠ 0 := by rw [hγ.det]; exact one_ne_zero
  have hh := congrArg (fun X => pull X γ⁻¹) he
  rw [pull_cancel _ hd] at hh
  rw [hh, show pull (c • pull A γ) γ⁻¹ = c • pull (pull A γ) γ⁻¹ by
    simp [pull], pull_cancel _ hd]

/-- For an invertible frame whose Gram matrix admits an independent image,
there is a symmetric form outside the span of `J` that vanishes on every integer
null column of the original form and inherits all its determinant-one
integral symmetries in this frame. -/
theorem independent_form {y : M3} (hd : y.det ≠ 0) (h : IndependentImage (gram y)) :
    ∃ B : M3, B.IsSymm ∧ (∀ c : ℝ, B ≠ c • J) ∧
      (∀ z : Z3, quadForm (gram y) (realCol z) = 0 → quadForm B (y.mulVec (realCol z)) = 0) ∧
      ∀ γ : M3, Change γ → pull (gram y) γ = gram y → pull (pull B y) γ = pull B y := by
  obtain ⟨L, hl⟩ := h
  let B := pull ((gram y).map L) y⁻¹
  have he : pull B y = (gram y).map L := by
    unfold B
    rw [← pull_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), pull_one]
  refine ⟨B, IsSymm_congr _ _ ((gram_symm y).map L), ?_, ?_, ?_⟩
  · intro c hc
    apply hl c
    rw [← he, hc]
    simp [gram, pull]
  · intro z hz
    rw [← quadForm_congr, ← pull, he, map_integer_value, hz, map_zero]
  · intro γ hγ hp
    rw [he, ← map_integral_pull L _ hγ, hp]

end MathlibExt.Dynamics.IndefiniteValues
