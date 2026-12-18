/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopStatistic
import Mathlib.Tactic

/-!
# The Bernoulli pair statistic: examples

The statistic vanishes for an arm without observations, and one success and one failure have
fitted likelihood `1 / 4`. Five successes of one arm against five failures of the other, the
endpoint case of the empirical means `1` and `0`, give the statistic `10 log 2`; the generalized
likelihood ratio form, the likelihood bound at `1 / 3 ≤ 2 / 3` and its equality at
`p = q = 1 / 2`, and the ordering of the empirical means are applied to these counts.
-/

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopStatistic

open Cslib.MachineLearning.Bandit.TrackAndStop MathlibExt.InformationTheory

-- `empiricalMean`: three successes and one failure give `3 / 4`; no observation gives `0`.
example : (empiricalMean 3 1 : ℝ) = 3 / 4 ∧ (empiricalMean 0 0 : ℝ) = 0 := by
  norm_num [empiricalMean]

-- An arm without observations gives the statistic `0`.
example (s f : ℕ) : pairStatistic 0 0 s f = 0 := by
  simp [pairStatistic]

-- One success and one failure have fitted likelihood `1 / 4`; no observation has `1`.
example : bernoulliMaxLik 1 1 = 1 / 4 ∧ bernoulliMaxLik 0 0 = 1 := by
  norm_num [bernoulliMaxLik, empiricalMean]

-- `bernoulliMaxLik_pos` for three successes and one failure, whose fitted likelihood is
-- `(3/4)^3 (1/4) = 27/256`.
example : 0 < bernoulliMaxLik 3 1 ∧ bernoulliMaxLik 3 1 = 27 / 256 :=
  ⟨bernoulliMaxLik_pos 3 1, by norm_num [bernoulliMaxLik, empiricalMean]⟩

-- `orderedLikelihoods`: the parameters `a = b = 1/2` give the value `1/16` for one success and
-- one failure on each arm.
example : (1 / 16 : ℝ) ∈ orderedLikelihoods 1 1 1 1 :=
  ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num⟩

/-- Five successes of the first arm against five failures of the second: the empirical means are
`1` and `0`, the pooled mean is `1/2`, and the statistic is `5 log 2 + 5 log 2`. -/
theorem pairStatistic_five : pairStatistic 5 0 0 5 = 10 * Real.log 2 := by
  have e1 : empiricalMean 5 0 = 1 := Subtype.ext (by norm_num [empiricalMean])
  have e0 : empiricalMean 0 5 = 0 := Subtype.ext (by norm_num [empiricalMean])
  have eh : ((empiricalMean (5 + 0) (0 + 5) : unitInterval) : ℝ) = 1 / 2 := by
    norm_num [empiricalMean]
  have hp0 : empiricalMean (5 + 0) (0 + 5) ≠ 0 := fun h => by
    have := congrArg (fun x : unitInterval => (x : ℝ)) h
    norm_num [eh] at this
  have hp1 : empiricalMean (5 + 0) (0 + 5) ≠ 1 := fun h => by
    have := congrArg (fun x : unitInterval => (x : ℝ)) h
    norm_num [eh] at this
  have k1 : (binaryRelativeEntropy 1 (empiricalMean (5 + 0) (0 + 5))).toReal = Real.log 2 := by
    rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h hp0) (fun h => absurd h hp1), eh,
      Set.Icc.coe_one, show (1 : ℝ) * Real.log (1 / (1 / 2)) +
        (1 - 1) * Real.log ((1 - 1) / (1 - 1 / 2)) = Real.log 2 by norm_num]
    exact ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))
  have k0 : (binaryRelativeEntropy 0 (empiricalMean (5 + 0) (0 + 5))).toReal = Real.log 2 := by
    rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h hp0) (fun h => absurd h hp1), eh,
      Set.Icc.coe_zero, show (0 : ℝ) * Real.log (0 / (1 / 2)) +
        (1 - 0) * Real.log ((1 - 0) / (1 - 1 / 2)) = Real.log 2 by norm_num]
    exact ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))
  unfold pairStatistic
  rw [ite_eq_right (by norm_num), e1, e0, ite_eq_left (by simp), k1, k0]
  push_cast
  ring

theorem exp_ten_log_two : Real.exp (10 * Real.log 2) = 1024 := by
  rw [show (10 : ℝ) * Real.log 2 = Real.log (2 ^ 10) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by norm_num)]
  norm_num

theorem bernoulliMaxLik_five_zero : bernoulliMaxLik 5 0 = 1 := by
  norm_num [bernoulliMaxLik, empiricalMean]

theorem bernoulliMaxLik_zero_five : bernoulliMaxLik 0 5 = 1 := by
  norm_num [bernoulliMaxLik, empiricalMean]

-- `pairStatistic_eq_log_sSup`: the ratio of the two constrained maximal likelihoods of these
-- counts has logarithm `10 log 2`.
example : Real.log (sSup (orderedLikelihoods 5 0 0 5) / sSup (orderedLikelihoods 0 5 5 0)) =
    10 * Real.log 2 := by
  rw [← pairStatistic_eq_log_sSup, pairStatistic_five]

-- `exp_pairStatistic_le` at the parameters `1/3 ≤ 2/3`: `2^10 ≤ 3^10`.
example : Real.exp (pairStatistic 5 0 0 5) ≤
    bernoulliMaxLik 5 0 * bernoulliMaxLik 0 5 /
      (((1 / 3 : ℝ) ^ 5 * (1 - 1 / 3) ^ 0) * ((2 / 3 : ℝ) ^ 0 * (1 - 2 / 3) ^ 5)) :=
  exp_pairStatistic_le (by norm_num) (by norm_num) (by norm_num) 5 0 0 5

-- `exp_pairStatistic_le` at the endpoint `p = q = 1/2` of its hypothesis `p ≤ q`.
example : Real.exp (pairStatistic 5 0 0 5) ≤
    bernoulliMaxLik 5 0 * bernoulliMaxLik 0 5 /
      (((1 / 2 : ℝ) ^ 5 * (1 - 1 / 2) ^ 0) * ((1 / 2 : ℝ) ^ 0 * (1 - 1 / 2) ^ 5)) :=
  exp_pairStatistic_le (by norm_num) le_rfl (by norm_num) 5 0 0 5

-- For these counts the bound at `p = q = 1/2` is an equality: both sides are `1024`.
example : Real.exp (pairStatistic 5 0 0 5) =
    bernoulliMaxLik 5 0 * bernoulliMaxLik 0 5 /
      (((1 / 2 : ℝ) ^ 5 * (1 - 1 / 2) ^ 0) * ((1 / 2 : ℝ) ^ 0 * (1 - 1 / 2) ^ 5)) := by
  rw [pairStatistic_five, exp_ten_log_two, bernoulliMaxLik_five_zero, bernoulliMaxLik_zero_five]
  norm_num

-- `empiricalMean_lt_of_pairStatistic_pos`: the positive statistic `10 log 2` forces both arms to
-- be observed and orders their empirical means.
example : 0 < 5 + 0 ∧ 0 < 0 + 5 ∧ (empiricalMean 0 5 : ℝ) < empiricalMean 5 0 :=
  empiricalMean_lt_of_pairStatistic_pos
    (by rw [pairStatistic_five]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num)))

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopStatistic
