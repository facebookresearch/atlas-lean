/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.LinearAlgebra.Matrix.SupervisedPCA

/-! # Regression tests for supervised PCA -/

open Matrix Matrix.SupervisedPCA

namespace Matrix.SupervisedPCATest

-- The row means are 2 and 1, so the signed and asymmetric examples detect missing centering.
private def data : Matrix (Fin 2) (Fin 3) ℝ := !![3, 1, 2; 2, 2, -1]
private def weaker : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private def stronger : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
private def signedResponse : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
private def asymmetric : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

private theorem feature_one : featureMatrix data 1 = diagonal ![2, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [featureMatrix_one_apply, data, Fin.sum_univ_three, diagonal_apply]

private theorem axes_feasible : strongerᵀ * stronger = 1 ∧ weakerᵀ * weaker = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [stronger, weaker, Matrix.mul_apply, Fin.sum_univ_two]

-- Non-unit normalizer (three observations), rectangular projection, strict separation.
private theorem hsic_axes : hsic (linearKernel data stronger) 1 = 3 / 2 ∧
    hsic (linearKernel data weaker) 1 = 1 / 2 := by
  constructor <;>
    norm_num [hsic_linearKernel, feature_one, stronger, weaker, trace, diag, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply]

-- Check the actual ordered spectrum, not just the values on two candidate axes.
private theorem spectrum_one :
    let h := featureMatrix_isHermitian data (isHermitian_one (n := Fin 3) (α := ℝ))
    h.eigenvalues₀ 0 = 6 ∧ h.eigenvalues₀ 1 = 2 := by
  intro h
  have he := h.sort_roots_charpoly_eq_eigenvalues₀
  conv_lhs at he => rw [feature_one]
  norm_num [charpoly_diagonal, Fin.prod_univ_two, List.ofFn_succ] at he
  have hr : (((Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C 6)).roots.sort
      (· ≥ ·)) = [6, 2] := by
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C]
    rw [add_comm]
    change ((6 : ℝ) ::ₘ ({2} : Multiset ℝ)).sort (· ≥ ·) = _
    have h62 : ∀ b ∈ ({2} : Multiset ℝ), 6 ≥ b := by
      intro b hb
      simp only [Multiset.mem_singleton] at hb
      subst b
      norm_num
    rw [Multiset.sort_cons _ _ _ h62]
    simp
  rw [hr, List.cons.injEq, List.cons.injEq] at he
  exact ⟨he.1.symm, he.2.1.symm⟩

private theorem greatest_three_samples : IsGreatest {z : ℝ | ∃ U : Matrix (Fin 2) (Fin 1) ℝ,
    Uᵀ * U = 1 ∧ hsic (linearKernel data U) 1 = z} (3 / 2) := by
  have h := isGreatest_hsic data isHermitian_one (show 1 ≤ 2 by decide)
  have he := spectrum_one.1
  let hQ := featureMatrix_isHermitian data (isHermitian_one (n := Fin 3) (α := ℝ))
  change (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin 0 = 6 at he
  norm_num [Fin.sum_univ_one, he] at h ⊢
  exact h

-- The gap is genuine, so the explicit second coordinate axis agrees with the spectral witness
-- up to a one-dimensional orthogonal transformation (a sign).
private theorem stronger_is_leading_axis :
    let hQ := featureMatrix_isHermitian data (isHermitian_one (n := Fin 3) (α := ℝ))
    ∃ R : orthogonalGroup (Fin 1) ℝ, stronger = hQ.leadingFrame (by decide) * R.val := by
  intro hQ
  apply hQ.eq_leadingFrame_mul_of_gap (by decide) (by decide) _ axes_feasible.1
  · have h := spectrum_one.1
    change (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin 0 = 6 at h
    rw [Fin.sum_univ_one]
    change _ = (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin 0
    rw [h, feature_one]
    norm_num [stronger, trace, diag, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  · change hQ.eigenvalues₀ 1 < hQ.eigenvalues₀ 0
    rw [spectrum_one.1, spectrum_one.2]
    norm_num

private theorem feature_signed : featureMatrix data signedResponse = diagonal ![2, -2] := by
  ext i j
  simp only [featureMatrix, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [data, signedResponse, diagonal_apply, centering, one_apply, vecMulVec_apply]

private theorem indefinite_response : signedResponse.IsHermitian ∧
    ¬ (featureMatrix data signedResponse).PosSemidef ∧
    hsic (linearKernel data stronger) signedResponse = -(1 / 2) := by
  refine ⟨isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _), ?_, ?_⟩
  · intro h
    have hn := h.diag_nonneg (i := 1)
    norm_num [feature_signed, diagonal_apply] at hn
  · norm_num [hsic_linearKernel, feature_signed, stronger, trace, diag, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply]

-- Centering need not remove asymmetry once there are three observations.
private theorem asymmetric_feature : ¬ (featureMatrix data asymmetric).IsHermitian := by
  intro h
  have hij := h.apply 0 1
  simp only [featureMatrix, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] at hij
  norm_num [data, asymmetric, centering, one_apply, vecMulVec_apply] at hij

private theorem empty_sample (K L : Matrix (Fin 0) (Fin 0) ℝ) : hsic K L = 0 := by simp [hsic, trace]
private theorem one_sample (K L : Matrix (Fin 1) (Fin 1) ℝ) : hsic K L = 0 := by simp [hsic]

-- No components: the optimizer theorem gives zero for any sample size and symmetric response.
private theorem no_components {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin p) (Fin 0) ℝ, Uᵀ * U = 1 ∧
      hsic (linearKernel X U) L = z} 0 := by
  simpa using isGreatest_hsic X hL (Nat.zero_le p)

-- With one observation the maximum is zero even with nonzero retained dimension.
private theorem singleton_maximum {p d : ℕ} (X : Matrix (Fin p) (Fin 1) ℝ)
    {L : Matrix (Fin 1) (Fin 1) ℝ} (hL : L.IsHermitian) (hd : d ≤ p) :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 ∧
      hsic (linearKernel X U) L = z} 0 := by
  simpa using isGreatest_hsic X hL hd

-- At full rank the maximum is (6 + 2) / (3 - 1)² = 2, not just the leading-axis score.
private theorem all_components : IsGreatest {z : ℝ | ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
    Uᵀ * U = 1 ∧ hsic (linearKernel data U) 1 = z} 2 := by
  have h := isGreatest_hsic data isHermitian_one (le_refl 2)
  obtain ⟨h₀, h₁⟩ := spectrum_one
  let hQ := featureMatrix_isHermitian data (isHermitian_one (n := Fin 3) (α := ℝ))
  change (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin 0 = 6 at h₀
  change (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin 1 = 2 at h₁
  norm_num [Fin.sum_univ_two, h₀, h₁] at h ⊢
  exact h

-- A tie can yield distinct maximizing lines: no change of coordinates relates these two axes.
private theorem tie_distinct_lines : (weakerᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * weaker).trace = 1 ∧
    (strongerᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * stronger).trace = 1 ∧
    ¬ ∃ R : Matrix (Fin 1) (Fin 1) ℝ, stronger = weaker * R := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [weaker, trace, diag, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [stronger, trace, diag, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨R, h⟩
    have hij := congrFun (congrFun h 1) 0
    norm_num [stronger, weaker, Matrix.mul_apply, Fin.sum_univ_one] at hij

-- Exact HSIC on a negative definite response, with two observations.
private theorem negative_response : hsic (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) = -1 := by
  norm_num [hsic, centering, trace, diag, Matrix.mul_apply, Fin.sum_univ_two,
    one_apply, vecMulVec_apply]

-- With a PSD response Gram matrix even a nonorthogonal projection has nonnegative HSIC.
private theorem projected_hsic_nonneg {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L.PosSemidef)
    (U : Matrix (Fin 2) (Fin 1) ℝ) : 0 ≤ hsic (linearKernel data U) L := by
  apply hsic_nonneg _ hL
  simpa only [linearKernel, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (Uᵀ * data)

-- With one feature [1,-1] and response -I, every feasible one-dimensional frame scores -2.
-- This checks the maximum over all frames, not just a negative score at one frame.
private theorem negative_maximum :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin 1) (Fin 1) ℝ, Uᵀ * U = 1 ∧
      hsic (linearKernel !![1, -1] U) (-1) = z} (-2) := by
  have score (U : Matrix (Fin 1) (Fin 1) ℝ) (hU : Uᵀ * U = 1) :
      hsic (linearKernel !![1, -1] U) (-1) = -2 := by
    rw [hsic_linearKernel, trace_mul_cycle, mul_eq_one_comm.mp hU, Matrix.one_mul]
    simp only [featureMatrix, trace, diag, Matrix.mul_apply, transpose_apply,
      Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [centering, one_apply, vecMulVec_apply]
  refine ⟨⟨1, by simp, score 1 (by simp)⟩, ?_⟩
  rintro z ⟨U, hU, rfl⟩
  exact (score U hU).le

end Matrix.SupervisedPCATest
