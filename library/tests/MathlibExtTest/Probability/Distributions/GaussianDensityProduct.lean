/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianDensityProduct

open MetaMathlibExt Matrix WithLp

-- The Gaussian density on `ℝ²` with identity covariance matrix and any mean integrates to `1`.
example (μ : EuclideanSpace ℝ (Fin 2)) : ∫ x, multivariateGaussianPDFReal μ 1 x = 1 :=
  integral_multivariateGaussianPDFReal μ PosDef.one

-- On `ℝ²`, the square of the density with identity covariance matrix is proportional to the
-- density with the same mean and covariance matrix `I / 2`: `N(x | μ, I)² ∝ N(x | μ, I / 2)`.
example (μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ w > 0, ∀ x, multivariateGaussianPDFReal μ 1 x ^ (2 : ℝ) =
      w * multivariateGaussianPDFReal μ ((2 : ℝ)⁻¹ • 1) x := by
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ two_ne_zero, one_smul, one_mul]
  have hP : (∑ _i ∈ ({()} : Finset Unit), (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosDef := by
    rw [Finset.sum_singleton, inv_one]
    exact PosDef.one.smul two_pos
  obtain ⟨w, hw, h⟩ := prod_rpow_multivariateGaussianPDFReal (s := ({()} : Finset Unit))
    (μ := fun _ => μ) (S := fun _ => 1) (fun _ _ => PosDef.one) (fun _ => 2) hP
  refine ⟨w, hw, fun x => ?_⟩
  have hx := h x
  rw [Finset.prod_singleton, Finset.sum_singleton, Finset.sum_singleton, inv_one, one_mulVec,
    hinv, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
    toLp_ofLp] at hx
  exact hx

-- On `ℝ²`, with the exponents `1` and `-1`: `N(x | μ, I / 2) · N(x | μ, I)⁻¹ ∝ N(x | μ, I)`.
example (μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ w > 0, ∀ x, multivariateGaussianPDFReal μ ((2 : ℝ)⁻¹ • 1) x ^ (1 : ℝ) *
        multivariateGaussianPDFReal μ 1 x ^ (-1 : ℝ) = w * multivariateGaussianPDFReal μ 1 x := by
  have hinv : ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, one_smul, one_mul]
  set S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(2 : ℝ)⁻¹ • 1, 1] with hS
  set c : Fin 2 → ℝ := ![1, -1] with hc
  have hsum : ∑ i, c i • (S i)⁻¹ = 1 := by
    rw [Fin.sum_univ_two]
    simp only [hS, hc, Matrix.cons_val_zero, Matrix.cons_val_one, hinv, inv_one, one_smul,
      neg_one_smul, two_smul]
    abel
  have hmean : ∑ i, c i • ((S i)⁻¹ *ᵥ ofLp μ) = ofLp μ := by
    rw [Fin.sum_univ_two]
    simp only [hS, hc, Matrix.cons_val_zero, Matrix.cons_val_one, hinv, inv_one, one_smul,
      one_mulVec]
    rw [smul_mulVec, one_mulVec, neg_one_smul, two_smul]
    abel
  have hSpd : ∀ i ∈ Finset.univ, (S i).PosDef := by
    intro i _
    fin_cases i
    · exact PosDef.one.smul (inv_pos.mpr two_pos)
    · exact PosDef.one
  obtain ⟨w, hw, h⟩ := prod_rpow_multivariateGaussianPDFReal (μ := fun _ => μ) hSpd c
    (hsum ▸ PosDef.one)
  refine ⟨w, hw, fun x => ?_⟩
  have hx := h x
  rw [hsum, hmean, Fin.prod_univ_two, inv_one, one_mulVec, toLp_ofLp] at hx
  simpa [hS, hc] using hx

-- The product rule for two factors on `ℝ²` with identity covariance matrices and equal means, with
-- the covariance and mean of the conclusion as the theorem writes them.
example (μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ w > 0, ∀ x, ∏ _i : Fin 2, multivariateGaussianPDFReal μ 1 x =
      w * multivariateGaussianPDFReal
        (toLp 2 ((∑ _i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹)⁻¹ *ᵥ
          ∑ _i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ofLp μ))
        (∑ _i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹)⁻¹ x :=
  prod_multivariateGaussianPDFReal Finset.univ_nonempty fun _ _ => PosDef.one
