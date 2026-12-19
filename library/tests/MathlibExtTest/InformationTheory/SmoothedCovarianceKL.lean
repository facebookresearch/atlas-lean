/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SmoothedCovarianceKL
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Matrix InformationTheory
open scoped BigOperators ENNReal MatrixOrder

namespace SmoothedCovarianceKLTest

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev P : Mat := !![1, 0; 0, 0]
private noncomputable abbrev Q : Mat := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

private lemma psd_projection (A : Mat) (ht : Aᵀ = A) (hs : A * A = A) :
    A.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, ht, hs] using
    Matrix.posSemidef_self_mul_conjTranspose A

example :
    P * Q ≠ Q * P ∧
      klDiv (multivariateGaussian 0 (1 + P)) (multivariateGaussian 0 (1 + Q)) ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
  have pt : Pᵀ = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.transpose_apply]
  have qt : Qᵀ = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.transpose_apply]
  have pp : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have qq : Q * Q = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hp := psd_projection P pt pp
  have hq := psd_projection Q qt qq
  constructor
  · intro he
    have h := congrArg (fun A : Mat => A 0 1) he
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h
  · have h := smoothed_covariance_kl P Q hp hq
    rw [CFC.sqrt_unique pp hp.nonneg, CFC.sqrt_unique qq hq.nonneg] at h
    have value : ((∑ i, ∑ j, (P i j - Q i j) ^ 2) / 2 : ℝ) = 1 / 2 := by
      norm_num [P, Q, Fin.sum_univ_two]
    rwa [value] at h

end SmoothedCovarianceKLTest
