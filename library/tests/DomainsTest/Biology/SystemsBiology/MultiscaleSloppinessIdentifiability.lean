/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.MultiscaleSloppinessIdentifiability
import MathlibExt.InformationTheory.ScalarGaussianKL

@[expose] public section

open SystemsBiology.MultiscaleSloppiness
open InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal

-- In the repaired theorem the usual additive unit Gaussian distinguishes its mean.
example (p₀ : ℝ) : ∀ δ > 0, 0 < sloppinessDenominator (fun p : ℝ => gaussianReal p 1) p₀ δ := by
  apply (fiber_eq_singleton_iff_pos_denominator (id : ℝ → ℝ) (fun p => gaussianReal p 1) p₀
    (fun δ _ => isCompact_sphere _ δ) ?_ ?_).1 rfl
  · change LowerSemicontinuous (fun p : ℝ => klDiv (gaussianReal p 1) (gaussianReal p₀ 1))
    simp_rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance
      _ _ 1 zero_lt_one]
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_id.sub continuous_const).pow 2).div_const _)).lowerSemicontinuous
  · exact fun _ hp => (gaussianReal_ext_iff.mp hp).1

-- The other point on the counterexample sphere has strictly positive divergence.
example : klDiv (gaussianReal ((3 : ℝ) ^ 2) 1) (gaussianReal ((1 : ℝ) ^ 2) 1) = 32 := by
  rw [squaredMeanGaussian_counterexample.2.1 3]
  norm_num

-- At radius zero the center itself is eligible, even for a separating Gaussian law.
example : sloppinessDenominator (fun p : ℝ => gaussianReal p 1) 1 0 = 0 := by
  unfold sloppinessDenominator
  simp
