/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.BetaPosteriorOdds

/-!
# Reciprocal Beta posterior success probabilities: tests

Checks of the exceedance probability and the two summability theorems: positivity with no data,
with two failures and with one success in two trials; the uniform case `1 - y` with no data; the
binomial distribution function at two trials and one success; the truncated failure count for more
successes than trials; a positive first term of the posterior-odds series; and both summability
theorems at strictly interior parameters.
-/

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.BetaPosteriorOdds

-- With no data, with two failures, or with one success in two trials, the threshold has strictly
-- positive posterior mass.
example {y : unitInterval} (hy : 0 < (y : ℝ)) (hy' : (y : ℝ) < 1) :
    0 < betaPosteriorExceedance 0 0 y ∧ 0 < betaPosteriorExceedance 2 0 y ∧
      0 < betaPosteriorExceedance 2 1 y :=
  ⟨betaPosteriorExceedance_pos (by decide) hy hy', betaPosteriorExceedance_pos (by decide) hy hy',
    betaPosteriorExceedance_pos (by decide) hy hy'⟩

-- After no observations the posterior is uniform: the upper tail at y equals 1-y.
example (y : unitInterval) : betaPosteriorExceedance 0 0 y = 1 - (y : ℝ) := by
  rw [betaPosteriorExceedance_eq_binomial_Iic le_rfl,
    show Iic (0 : ℕ) = {0} by ext; simp, binomial_real_singleton]
  norm_num

-- After one success in two trials, the upper tail of `Beta(2, 2)` at `y` is the probability that
-- `Bin(3, y)` is at most one.
example (y : unitInterval) :
    betaPosteriorExceedance 2 1 y = (binomial 3 y).real (Iic 1) :=
  betaPosteriorExceedance_eq_binomial_Iic (by decide) y

-- With more successes than trials the failure count is truncated at zero.
example (y : unitInterval) :
    betaPosteriorExceedance 1 3 y = (betaMeasure 4 1).real (Ioi (y : ℝ)) := by
  rw [betaPosteriorExceedance]
  norm_num

-- The first term of the posterior-odds series is positive: with no data and `y = 1 / 4` the odds
-- against exceeding `y` are `1 / 3`.
example : 0 < ∫ s, (betaPosteriorExceedance 0 s (⟨1/4, by norm_num, by norm_num⟩ : unitInterval))⁻¹
    - 1 ∂binomial 0 (⟨1/2, by norm_num, by norm_num⟩ : unitInterval) := by
  rw [binomial_zero, integral_dirac, betaPosteriorExceedance_eq_binomial_Iic le_rfl,
    show Iic (0 : ℕ) = {0} by ext; simp, binomial_real_singleton]
  norm_num

-- Both summability theorems at strictly interior parameters.
example : Summable fun n : ℕ ↦
    ∫ s, (betaPosteriorExceedance n s (⟨1/4, by norm_num, by norm_num⟩ : unitInterval))⁻¹ - 1
      ∂binomial n (⟨1/2, by norm_num, by norm_num⟩ : unitInterval) :=
  summable_integral_betaPosteriorExceedance_inv_sub_one (by norm_num) (by norm_num) (by norm_num)

example : Summable fun n : ℕ ↦
    ∫ s, (if (n + 1 : ℝ) * ((⟨3/4, by norm_num, by norm_num⟩ : unitInterval) : ℝ) < (s : ℝ)
      then (1 : ℝ) else 0) ∂binomial n (⟨1/2, by norm_num, by norm_num⟩ : unitInterval) :=
  summable_integral_binomial_smoothed_overestimate (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.Probability.Distributions.BetaPosteriorOdds
