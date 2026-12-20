/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.HammersleyChapmanRobbins

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.HCR
open scoped ENNReal

-- A parameter change between distinguishable point masses is singular, not a zero denominator.
example : pearson (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = ∞ := by
  have h : ¬ Measure.dirac (0 : ℝ) ≪ Measure.dirac (1 : ℝ) := by
    intro ac
    have h0 := @ac {0} (by simp [Measure.dirac_apply' _ (measurableSet_singleton _)])
    simp at h0
  simp [pearson, h]

-- Identical laws have zero divergence (their density with respect to each other is one).
example (P : Measure ℝ) [IsProbabilityMeasure P] : pearson P P = 0 := by
  rw [pearson, ite_eq_left Measure.AbsolutelyContinuous.rfl]
  have h : (fun x => (P.rnDeriv P x).toReal) =ᵐ[P] fun _ => (1 : ℝ) := by
    filter_upwards [Measure.rnDeriv_self P] with x hx; simp [hx]
  rw [evariance_congr h, evariance_eq_lintegral_ofReal]; simp
