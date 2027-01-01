/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.SubgaussianEvenMoments

/-!
# Tests for the even moments of sub-Gaussian variables

* The second moment: `E[X ^ 2] ≤ 4 √2 c`.
* The fourth moment from the second bound: `E[X ^ 4] ≤ 8 √e √5 c ^ 2`.
* With variance proxy `0`, the second moment is at most `0`.
-/

namespace MathlibExtTest.Probability.Concentration.SubgaussianEvenMoments

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

example {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ 4 * √2 * c := by
  have h := (hX.integral_pow_two_mul_le 1).2.1
  norm_num at h
  linarith

example {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ^ 4 ∂μ ≤ 8 * √(exp 1) * √5 * c ^ 2 := by
  have h := (hX.integral_pow_two_mul_le 2).2.2
  norm_num at h
  ring_nf at h ⊢
  linarith

example {X : Ω → ℝ} (hX : HasSubgaussianMGF X 0 μ) : ∫ ω, X ω ^ 2 ∂μ ≤ 0 := by
  simpa using (hX.integral_pow_two_mul_le 1).2.1

end MathlibExtTest.Probability.Concentration.SubgaussianEvenMoments
