/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.BrownianNearMaximum
public import MathlibExt.Probability.BrownianMotionExistence
public import MathlibExt.Probability.OrnsteinUhlenbeck

/-!
# Rises and near-maximal times of a Brownian motion: tests

* The bounds apply to a Brownian motion with measurable values and continuous paths, which
  exists: the continuous modification of the coordinate process of the Brownian law on paths.
* At the time `t = 1/2` the bound on near-maximal times is `(4/π) η²`.
-/

public section

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.BrownianNearMaximumTests

open MeasureTheory ProbabilityTheory Set Real Cslib.MachineLearning.OptimisticOptimization
open scoped NNReal ENNReal

-- A Brownian motion with measurable values and continuous paths exists.
theorem exists_brownian : ∃ (μ : Measure (ℝ≥0 → ℝ)) (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
    IsBrownianReal W μ ∧ (∀ t, Measurable (W t)) ∧ ∀ ω, Continuous (W · ω) := by
  obtain ⟨μ, hB⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hWm, hWc, -, hW⟩ :=
    hB.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  exact ⟨μ, W, hW, hWm, hWc⟩

-- At `t = 1/2`, a time is within `η` of the maximum with probability at most `(4/π) η²`.
example (η : ℝ) (hη : 0 ≤ η) : ∃ (μ : Measure (ℝ≥0 → ℝ)) (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
    IsBrownianReal W μ ∧ μ {ω | (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - η ≤ W (1 / 2) ω} ≤
      ENNReal.ofReal (4 / π * η ^ 2) := by
  obtain ⟨μ, W, hW, hWm, hWc⟩ := exists_brownian
  refine ⟨μ, W, hW, ?_⟩
  have h := (measure_rise_and_near_max_le hW hWm hWc hη).2.1 (1 / 2) (by norm_num)
    (by rw [← NNReal.coe_lt_coe]; norm_num)
  refine h.trans_eq ?_
  congr 1
  have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [e, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  field_simp
  ring

end CSLibExtTest.MachineLearning.OptimisticOptimization.BrownianNearMaximumTests
