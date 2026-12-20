/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Statistics.RobustConfidenceBound

/-! # Tests for robust confidence bounds -/

open MeasureTheory MathlibExt.Probability.Statistics

-- The endpoint ε = 1 is allowed. At a point mass, the matching constant statistic
-- meets both bounds for every positive sample size and every admissible level.
example (a : ℝ) :
    (⟨fun _ _ _ => a, fun _ _ => measurable_const⟩ : MeanEstimator).HasRobustConfidenceBound
      (Measure.dirac a) 1 1 1 := by
  refine ⟨inferInstance, integrable_dirac (by simp), ⟨zero_lt_one, le_rfl⟩,
    zero_lt_one, zero_lt_one, ?_⟩
  intro n δ
  have hlog := Real.log_nonneg ((one_le_div δ.property.1).2 δ.property.2.le)
  have hr : 0 ≤ (1 : ℝ) ^ (1 / (1 + (1 : ℝ))) *
      (1 * Real.log (1 / δ.val) / (n.val : ℝ)) ^ ((1 : ℝ) / (1 + 1)) := by positivity
  simp only [integral_dirac, le_add_of_nonneg_right hr, Set.ofPred_true, probReal_univ]
  exact ⟨sub_le_self _ δ.property.1.le, sub_le_self _ δ.property.1.le⟩

-- The lower endpoint ε = 0 is excluded, independently of the estimator.
example (est : MeanEstimator) (P : Measure ℝ) (c v : ℝ) :
    ¬est.HasRobustConfidenceBound P 0 c v := fun h => (lt_irrefl (0 : ℝ)) h.2.2.1.1

-- Even if the integral happens to be zero, the zero measure is not a sampling law.
example (est : MeanEstimator) (ε c v : ℝ) : ¬est.HasRobustConfidenceBound 0 ε c v := by
  intro h
  simpa using h.1.measure_univ
