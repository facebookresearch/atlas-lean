/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.OneSparseGaussianRisk
import Mathlib.Tactic.NormNum

/-! # Tests for one-sparse Gaussian prediction risk -/

open Matrix Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OneSparseGaussian

/-- A coefficient of one half predicts the normalized signal exactly at variance four.
There are no other coordinates. -/
example :
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (diagonal fun _ => 4)
    (∫ z, (z 0 / √4 - ⟪w, z⟫) ^ 2 ∂μ) = 0 := by
  intro w μ
  have h := regression_risk (d := 1) (by decide) (fun _ => 4) (by norm_num) 0 w
  have hs : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  norm_num [w, hs, sum_erase_eq_sub (mem_univ _), Fin.sum_univ_succ] at h ⊢
  exact h

/-- Predicting the second coordinate with twice the first adds four to the unit signal risk. -/
example :
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diagonal fun _ => 1)
    (∫ z, (z 1 - ⟪w, z⟫) ^ 2 ∂μ) = 5 := by
  intro w μ
  have h := regression_risk (d := 2) (by decide) (fun _ => 1) (by simp) 1 w
  norm_num [w, μ, sum_erase_eq_sub (mem_univ _), Fin.sum_univ_succ, Real.sq_sqrt] at h ⊢
  exact h

end Cslib.MachineLearning.OneSparseGaussian
