/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.CentralizedConcordance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Examples for centralized concordance

Two nonconstant raw rows with four observations and unequal means can be perfectly negatively
correlated or orthogonal after centering. A zero row is not a valid standardized profile.
-/

namespace MathlibExtTest.Probability.Statistics.CentralizedConcordanceTests

open Matrix MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.CentralizedConcordance

private def opposite : Matrix (Fin 2) (Fin 4) ℝ := !![2, 2, 4, 4; 9, 9, 5, 5]
private def orthogonal : Matrix (Fin 2) (Fin 4) ℝ := !![2, 2, 4, 4; 6, 8, 6, 8]

private theorem opposite_valid : Admissible opposite := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i <;> exact ⟨0, 2, by norm_num [opposite]⟩

private theorem orthogonal_valid : Admissible orthogonal := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨0, 2, by norm_num [orthogonal]⟩
  · exact ⟨0, 1, by norm_num [orthogonal]⟩

private theorem opposite_pearson : empiricalPearson opposite 0 1 = -1 := by
  rw [← gram_eq_pearson opposite_valid]
  norm_num [Matrix.mul_apply, Function.swap, standardized, length, centered, PCA.center,
      PCA.colMean, opposite, Fin.sum_univ_succ]

private theorem opposite_cci : cci opposite = 1 := by
  apply (cci_eq_one_iff_perfect opposite_valid).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> rw [← gram_eq_pearson opposite_valid] <;>
    norm_num [Matrix.mul_apply, Function.swap, standardized, length, centered, PCA.center,
      PCA.colMean, opposite, Fin.sum_univ_succ]

private theorem orthogonal_gram : standardized orthogonal * (standardized orthogonal)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Function.swap, standardized, length, centered, PCA.center,
      PCA.colMean, orthogonal, Fin.sum_univ_succ, Matrix.one_apply]

private theorem orthogonal_cci : cci orthogonal = 1 / 2 := by
  let H := standardized orthogonal * (standardized orthogonal)ᵀ
  have hh : H.IsHermitian := (gram_properties orthogonal_valid).1.isHermitian
  have top := PCA.rayleigh_orderedEigenbasis hh 0
  have rw1 (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) : PCA.rayleigh H ⇑x = 1 := by
    change PCA.rayleigh (standardized orthogonal * _) _ = _
    rw [orthogonal_gram, PCA.rayleigh, one_mulVec]
    apply div_self
    have hnorm := EuclideanSpace.real_norm_sq_eq x
    rw [hx, one_pow] at hnorm
    simpa only [dotProduct, ← sq, ← hnorm] using (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [rw1 _ ((PCA.orderedEigenbasis hh).orthonormal.1 0)] at top
  rw [cci_eq_gram orthogonal_valid]
  exact congrArg (· / (2 : ℝ)) top.symm

private theorem invalid_zero_scale :
    ¬Admissible (affineRows opposite (fun _ => 0) (fun _ => 0)) := by
  intro h
  obtain ⟨i, j, he⟩ := h.nonconstant 0
  simp [affineRows] at he

private theorem invalid_one_sample (G : Matrix (Fin 2) (Fin 1) ℝ) : ¬Admissible G :=
  fun h => (by decide : ¬3 ≤ 1) h.three_samples

private theorem orthogonal_component : PCA.varianceExplained (standardized orthogonal)ᵀ 1 = 1 / 2 :=
  (cci_eq_varianceExplained orthogonal_valid).symm.trans orthogonal_cci

private theorem invalid_empty (G : Matrix (Fin 0) (Fin 3) ℝ) : ¬Admissible G :=
  fun h => (by decide : ¬2 ≤ 0) h.two_rows

private def tall : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 3, -1; 1, 3, -1; 1, 3, -1; 1, 3, -1]

private theorem tall_valid : Admissible tall := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i <;> exact ⟨0, 1, by norm_num [tall]⟩

private theorem tall_signed : SignedRows (standardized tall) 0 := by
  refine ⟨fun _ => 1, by simp, ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [vecMulVec, standardized, length, centered, PCA.center, PCA.colMean, tall,
      Fin.sum_univ_succ]

private theorem tall_top : (toEuclideanLin (standardized tall)).singularValues 0 ^ 2 = 4 ∧
    (toEuclideanLin (standardized tall)).singularValues 1 = 0 := by
  have hp := (perfect_iff_signed tall_valid 0).mpr tall_signed
  exact ⟨(perfect_spectrum tall_valid hp).1, (perfect_spectrum tall_valid hp).2 1 le_rfl⟩

private theorem signed_scale_test :
    cci (affineRows orthogonal ![-2, 3] ![11, -4]) = 1 / 2 := by
  rw [cci_affine orthogonal_valid (fun i => by fin_cases i <;> norm_num), orthogonal_cci]

end MathlibExtTest.Probability.Statistics.CentralizedConcordanceTests
