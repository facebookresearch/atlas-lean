/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Basic

/-!
# Joint convexity of the matrix-fractional function

The matrix-fractional function `(x, A) ↦ xᵀ A⁻¹ x` is jointly convex on vectors and positive
definite matrices: for `0 ≤ t ≤ 1`, the value at the convex combination `(t x₁ + (1 - t) x₂,
t A₁ + (1 - t) A₂)` is at most `t x₁ᵀ A₁⁻¹ x₁ + (1 - t) x₂ᵀ A₂⁻¹ x₂`. The proof uses the variational
formula `xᵀ A⁻¹ x = sup_y (2 yᵀ x - yᵀ A y)`.

## Main results

* `Matrix.dotProduct_inv_mulVec_convex_comb_le`
-/

@[expose] public section

open Matrix

private lemma key_lemma {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (x y : Fin n → ℝ) :
    2 * (y ⬝ᵥ x) - y ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hAU : IsUnit A := hA.isUnit
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hAU
  have hAsymm : Aᵀ = A := by
    have h := hA.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hAinvx : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv A hAdet, one_mulVec]
  set z := y - A⁻¹ *ᵥ x
  have hz : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    have h := hA.posSemidef.dotProduct_mulVec_nonneg z
    rwa [star_trivial] at h
  have h1 : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAsymm, hAinvx, dotProduct_comm]
  have h2 : (A⁻¹ *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_comm _ _
  have hAz : A *ᵥ z = A *ᵥ y - x := by
    simp only [z, mulVec_sub, hAinvx]
  have hexpand : z ⬝ᵥ (A *ᵥ z) = y ⬝ᵥ (A *ᵥ y) - y ⬝ᵥ x -
      ((A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ y) - (A⁻¹ *ᵥ x) ⬝ᵥ x) := by
    rw [hAz]
    simp only [z, sub_dotProduct, dotProduct_sub]
    ring
  linarith [hexpand, h1, h2, hz]

private lemma convex_comb_posDef {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • A₁ + (1 - t) • A₂).PosDef := by
  by_cases ht : t = 0
  · subst ht; simpa using hA₂
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    exact (hA₁.smul htp).add_posSemidef (hA₂.posSemidef.smul (sub_nonneg.mpr ht1))

namespace Matrix

/-- For positive definite `A₁`, `A₂` and `0 ≤ t ≤ 1`, the quadratic form of `(t A₁ + (1 - t) A₂)⁻¹`
at the real vector `t x₁ + (1 - t) x₂` is at most `t * x₁ ⬝ᵥ A₁⁻¹ *ᵥ x₁ + (1 - t) * x₂ ⬝ᵥ A₂⁻¹ *ᵥ x₂`. -/
theorem dotProduct_inv_mulVec_convex_comb_le {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (x₁ x₂ : Fin n → ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • x₁ + (1-t) • x₂) ⬝ᵥ ((t • A₁ + (1-t) • A₂)⁻¹ *ᵥ (t • x₁ + (1-t) • x₂))
    ≤ t * (x₁ ⬝ᵥ (A₁⁻¹ *ᵥ x₁)) + (1-t) * (x₂ ⬝ᵥ (A₂⁻¹ *ᵥ x₂)) := by
  set w := t • x₁ + (1 - t) • x₂
  set C := t • A₁ + (1 - t) • A₂
  have hC : C.PosDef := convex_comb_posDef A₁ A₂ hA₁ hA₂ t ht0 ht1
  have hCdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC.isUnit
  set y := C⁻¹ *ᵥ w
  have hCy : C *ᵥ y = w := by
    simp only [y, mulVec_mulVec, mul_nonsing_inv C hCdet, one_mulVec]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hLHS : w ⬝ᵥ y = y ⬝ᵥ (C *ᵥ y) := by
    rw [hCy]; exact dotProduct_comm w y
  have hCmv : C *ᵥ y = t • (A₁ *ᵥ y) + (1 - t) • (A₂ *ᵥ y) := by
    simp only [C, add_mulVec, smul_mulVec]
  have hqf : y ⬝ᵥ (C *ᵥ y) = t * (y ⬝ᵥ (A₁ *ᵥ y)) + (1 - t) * (y ⬝ᵥ (A₂ *ᵥ y)) := by
    rw [hCmv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hyw : y ⬝ᵥ w = t * (y ⬝ᵥ x₁) + (1 - t) * (y ⬝ᵥ x₂) := by
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hCyw : y ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ w := by rw [hCy]
  have hk1 : 2 * (y ⬝ᵥ x₁) - y ⬝ᵥ (A₁ *ᵥ y) ≤ x₁ ⬝ᵥ (A₁⁻¹ *ᵥ x₁) :=
    key_lemma A₁ hA₁ x₁ y
  have hk2 : 2 * (y ⬝ᵥ x₂) - y ⬝ᵥ (A₂ *ᵥ y) ≤ x₂ ⬝ᵥ (A₂⁻¹ *ᵥ x₂) :=
    key_lemma A₂ hA₂ x₂ y
  have hk1' := mul_le_mul_of_nonneg_left hk1 ht0
  have hk2' := mul_le_mul_of_nonneg_left hk2 h1t
  linarith [hLHS, hqf, hyw, hCyw, hk1', hk2']

end Matrix
