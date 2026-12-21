/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PVECalibratedEffectSizePrior
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the PVE-calibrated effect-size prior

The two centered columns are perfectly correlated but have empirical variances one and four.
-/

namespace DomainsTest.Biology.StatisticalGenetics.PVECalibratedEffectSizePrior

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.PVECalibratedEffectSizePriorWanted

private def X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; -1, -2]

-- Fixing the proxy at one half fixes its odds at one, not the per-effect variance.
example : calibratedEffectVariance X ![true, false] (1 / 2) = 1 ∧
    calibratedEffectVariance X (fun _ => true) (1 / 2) = 1 / 5 := by
  norm_num [calibratedEffectVariance, includedVariance, covariateVariance, X, Fin.sum_univ_two]

-- The totalized formula also specifies the empty model and the singular endpoint.
example (h : ℝ) : calibratedEffectVariance X (fun _ => false) h = 0 ∧
    calibratedEffectVariance X (fun _ => true) 1 = 0 := by
  simp [calibratedEffectVariance, includedVariance]

-- With collinear columns nonzero effects can cancel, giving zero realized PVE.
example : proportionVarianceExplained X ![2, -1] 4 = 0 := by
  norm_num [proportionVarianceExplained, relativeGeneticVariance, Matrix.mulVec, dotProduct,
    X, Fin.sum_univ_two]

-- Two independent unit Gaussian coefficients at precision four give mean relative variance
-- twenty. Under the uniform calibration prior the odds exceed three with probability one quarter.
example :
    (∫ b, relativeGeneticVariance X b 4 ∂Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) = 20 ∧
      (cond (volume : Measure ℝ) (Set.Ioo 0 1)) {h | 3 < h / (1 - h)} =
        ENNReal.ofReal (1 / 4) := by
  let μ := fun _ : Fin 2 => gaussianReal 0 1
  let Q := cond (volume : Measure ℝ) (Set.Ioo 0 1)
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure_of_finite
    (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
  have hc (j) : ∑ i, X i j = 0 := by fin_cases j <;> norm_num [X, Fin.sum_univ_two]
  have hS : includedVariance X (fun _ => true) = 5 := by
    norm_num [includedVariance, covariateVariance, X, Fin.sum_univ_two]
  have h := pve_calibrated_effect_size_prior X (by decide) hc (fun _ => true) 4 (by norm_num) 2
    (Measure.pi μ) id (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun j => by convert (measurePreserving_eval μ j).hasLaw using 1 <;> norm_num [μ])
    Q id (fun _ _ => true) pdf.IsUniform.cond measurable_const (indepFun_const_right _ _)
    (by simp [hS])
  obtain ⟨_, hmean, _, _, _, _, _, _, htail, _⟩ := h
  constructor
  · norm_num [μ, hS] at hmean
    exact hmean
  · simpa only [Q, id_eq, show ((1 + 3 : ℝ)⁻¹) = 1 / 4 by norm_num] using htail 3 (by norm_num)

end DomainsTest.Biology.StatisticalGenetics.PVECalibratedEffectSizePrior
