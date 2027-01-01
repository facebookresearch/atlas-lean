/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CorrectedPopulationCorrection

/-!
# Tests for the bias and variance of corrected population correction

Four individuals, three variants and Gaussian noise of standard deviation `2`. The two variants
other than the tested one have singular values `4√2/5 > 3√2/5`. The tested variant has inner
products `2/3` and `1/3` with the two left singular vectors, and it is not in their span: the fits
with `k = 0`, `k = 1` and `k = 2` components have `D = 1`, `D = 5/9` and `D = 4/9`. The
coefficients are `β = (1, 2, 1)`, which gives `γ = (12/5, 3/5)`.
-/

namespace DomainsTest.Biology.CorrectedPopulationCorrection

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.LinearModel
open WantedExt.Biology.StatisticalGenetics

/-- Three standardized variants on four individuals; the first column is tested. -/
private noncomputable def X : Matrix (Fin 4) (Fin 3) ℝ :=
  !![5 / 6, 7 / 10, 1 / 10; -1 / 6, 1 / 10, 7 / 10; -1 / 2, -1 / 10, -7 / 10;
    -1 / 6, -7 / 10, -1 / 10]

/-- The coefficients of the three variants. -/
private def β : Fin 3 → ℝ := ![1, 2, 1]

/-- The left singular vectors of the last two columns of `X`. -/
private noncomputable def U : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1 / 2, 1 / 2; 1 / 2, -1 / 2; -1 / 2, 1 / 2; -1 / 2, -1 / 2]

/-- The right singular vectors of the last two columns of `X`. -/
private noncomputable def V : Matrix (Fin 2) (Fin 2) ℝ :=
  !![√2 / 2, √2 / 2; √2 / 2, -(√2 / 2)]

/-- The singular values of the last two columns of `X`. -/
private noncomputable def s : Fin 2 → ℝ := ![4 * √2 / 5, 3 * √2 / 5]

/-- The law `N(0, 4 I)` of the noise. -/
private noncomputable def noise : ProbabilityMeasure (EuclideanSpace ℝ (Fin 4)) :=
  ⟨multivariateGaussian 0 ((2 : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)), inferInstance⟩

/-- The CPC estimate with `k` principal components at the noise vector `e`. -/
private noncomputable def estimate {k : ℕ} (hk : k ≤ 2) (e : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  olsEstimator (Matrix.of fun i => Fin.cons (X.col 0 i) (U.submatrix id (Fin.castLE hk) i) :
    Matrix (Fin 4) (Fin (k + 1)) ℝ) (X *ᵥ β + e.ofLp) 0

private theorem svd : X.submatrix id Fin.succ = U * diagonal s * Vᵀ := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, submatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [X, U, V, s] <;> linarith

private theorem gamma : (diagonal s * Vᵀ) *ᵥ (β ∘ Fin.succ) = ![12 / 5, 3 / 5] := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  ext j
  fin_cases j <;>
    simp [β, V, s, mulVec, dotProduct, diagonal_mul, Fin.sum_univ_two] <;>
    linarith

private theorem inner_zero : X.col 0 ⬝ᵥ U.col 0 = 2 / 3 := by
  norm_num [X, U, dotProduct, Fin.sum_univ_four]

private theorem inner_one : X.col 0 ⬝ᵥ U.col 1 = 1 / 3 := by
  norm_num [X, U, dotProduct, Fin.sum_univ_four]

/-- `cpc_bias_variance` at this instance, for `k` components with `0 < D`. The first coefficient
is `β 0 = 1` and the noise variance is `4`. -/
private theorem instance_bias_variance {k : ℕ} (hk : k ≤ 2) {D : ℝ}
    (hD : 1 - ∑ i : Fin k, (X.col 0 ⬝ᵥ U.col (Fin.castLE hk i)) ^ 2 = D) (hpos : 0 < D) :
    ∫ e, estimate hk e ∂(noise : Measure (EuclideanSpace ℝ (Fin 4))) - 1 =
        (∑ j : Fin 2 with k ≤ j.val, (X.col 0 ⬝ᵥ U.col j) * ![12 / 5, 3 / 5] j) / D ∧
      variance (estimate hk) noise = 4 / D := by
  have hsum (j : Fin 3) : ∑ i, X i j = 0 := by
    fin_cases j <;> norm_num [X, Fin.sum_univ_four]
  have hnorm (j : Fin 3) : X.col j ⬝ᵥ X.col j = 1 := by
    fin_cases j <;> norm_num [X, dotProduct, Fin.sum_univ_four, Matrix.col]
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.mul_apply, Fin.sum_univ_four]
  have hV : Vᵀ * V = 1 := by
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hpos2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs : StrictAnti s := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    simp only [s, Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, cons_val_zero,
      cons_val_one]
    linarith
  have hs0 (j : Fin 2) : 0 < s j := by
    fin_cases j <;> simp [s]
  have hD' : X.col 0 ⬝ᵥ X.col 0 - (X.col 0 ᵥ* U.submatrix id (Fin.castLE hk)) ⬝ᵥ
      (X.col 0 ᵥ* U.submatrix id (Fin.castLE hk)) = D := by
    rw [hnorm, ← hD, dotProduct]
    simp only [pow_two]
    rfl
  obtain ⟨hbias, hvar⟩ := cpc_bias_variance noise X β 2 id HasLaw.id U V s hk hsum hnorm hU hV hs
    hs0 svd (hD'.symm ▸ hpos)
  rw [gamma, hD'] at hbias
  rw [hD'] at hvar
  exact ⟨hbias, hvar.trans (by norm_num)⟩

-- `k = 0`: only the tested variant enters the fit, and both components contribute to the bias.
example :
    ∫ e, estimate (Nat.zero_le 2) e ∂(noise : Measure (EuclideanSpace ℝ (Fin 4))) - 1 = 9 / 5 ∧
      variance (estimate (Nat.zero_le 2)) noise = 4 := by
  obtain ⟨hb, hv⟩ := instance_bias_variance (Nat.zero_le 2) (D := 1) (by simp) one_pos
  norm_num [Finset.sum_filter, Fin.sum_univ_two, inner_zero, inner_one] at hb hv ⊢
  exact ⟨hb, hv⟩

-- `k = 1`: the first component is removed, so only the second contributes to the bias.
example :
    ∫ e, estimate one_le_two e ∂(noise : Measure (EuclideanSpace ℝ (Fin 4))) - 1 = 9 / 25 ∧
      variance (estimate one_le_two) noise = 36 / 5 := by
  obtain ⟨hb, hv⟩ := instance_bias_variance one_le_two (D := 5 / 9)
    (by norm_num [inner_zero]) (by norm_num)
  norm_num [Finset.sum_filter, Fin.sum_univ_two, inner_zero, inner_one] at hb hv ⊢
  exact ⟨hb, hv⟩

-- `k = r = 2`: the estimate is unbiased, and its variance is the largest of the three.
example :
    ∫ e, estimate le_rfl e ∂(noise : Measure (EuclideanSpace ℝ (Fin 4))) - 1 = 0 ∧
      variance (estimate le_rfl) noise = 9 := by
  obtain ⟨hb, hv⟩ := instance_bias_variance le_rfl (D := 4 / 9)
    (by norm_num [Fin.sum_univ_two, inner_zero, inner_one]) (by norm_num)
  norm_num [Finset.sum_filter, Fin.sum_univ_two, inner_zero, inner_one] at hb hv ⊢
  exact ⟨hb, hv⟩

end DomainsTest.Biology.CorrectedPopulationCorrection
