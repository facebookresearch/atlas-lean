/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Statistics.MultipleTesting.CanonicalJointNormalInformationTime

/-! # Tests for the canonical joint normal law at information times -/

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.CanonicalJointNormalInformationTime

open MeasureTheory ProbabilityTheory

-- The only look occurs before the maximum information level: t = 1/4 and η = 6.
example : canonicalJointNormalInformationTime (gaussianReal 3 1) 1 (by decide) (fun _ => 1) 4
    (by norm_num) (fun a b h => (ne_of_lt h (Subsingleton.elim a b)).elim) (by norm_num) 3
    (fun x _ => x) := by
  have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 3 1) := IsGaussian.hasGaussianLaw_id
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, hsqrt]
  refine ⟨h.map_fun (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ), ?_, ?_⟩
  · intro k
    norm_num [integral_id_gaussianReal, hsqrt, ht]
  · intro j k _
    rw [covariance_self (by fun_prop), variance_fun_id_gaussianReal]
    norm_num

-- The definition does not accept an otherwise Gaussian statistic with variance two.
example : ¬ canonicalJointNormalInformationTime (gaussianReal 3 2) 1 (by decide) (fun _ => 1) 4
    (by norm_num) (fun a b h => (ne_of_lt h (Subsingleton.elim a b)).elim) (by norm_num) 3
    (fun x _ => x) := by
  intro h
  have hvar := (h.2.2 0 0 le_rfl).1
  rw [covariance_self (by fun_prop), variance_fun_id_gaussianReal] at hvar
  norm_num at hvar

end MathlibExtTest.Probability.Statistics.MultipleTesting.CanonicalJointNormalInformationTime
