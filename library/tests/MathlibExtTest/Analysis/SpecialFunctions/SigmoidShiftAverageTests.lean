/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import MathlibExt.Analysis.SpecialFunctions.SigmoidShiftAverage
import Mathlib.Tactic.NormNum

/-!
# Tests for averages of a logistic function at shifted points

* `log_two_log_three`: with the difference `log 2` and the shift `log 3`, the two values are
  `6/7` and `2/5`, their average is `22/35`, the mean of their log-odds is `log 2`, half the
  difference of their log-odds is `log 3`, and the log-odds of the average is `log (22/13)`,
  between `0` and `log 2`.
* `shift_zero`: with no shift the average is the value `σ(Δ)` itself.
* `difference_zero`: with no difference the average is `1/2` for every shift.
* `one_order_log`: with the difference `log 2` and the shift `log 3`, the lower answer read first
  wins with probability `3/5 > 1/2`.
* `pair_of_probabilities`: the probabilities `6/7` and `2/5` come from exactly one pair
  `(Δ, b)`.
-/

open Real MathlibExt.Analysis.SpecialFunctions.SigmoidShiftAverage

namespace MathlibExtTest.Analysis.SpecialFunctions.SigmoidShiftAverage

theorem log_two_log_three :
    sigmoid (log 2 + log 3) = 6 / 7 ∧ sigmoid (log 2 - log 3) = 2 / 5 ∧
      (sigmoid (log 2 + log 3) + sigmoid (log 2 - log 3)) / 2 = 22 / 35 ∧
      (logOdds (sigmoid (log 2 + log 3)) + logOdds (sigmoid (log 2 - log 3))) / 2 = log 2 ∧
      (logOdds (sigmoid (log 2 + log 3)) - logOdds (sigmoid (log 2 - log 3))) / 2 = log 3 ∧
      averagedLogOdds (log 2) (log 3) = log (22 / 13) ∧
      0 < averagedLogOdds (log 2) (log 3) ∧ averagedLogOdds (log 2) (log 3) < log 2 := by
  have e2 : log 2 + log 3 = log 6 - log 1 := by
    rw [log_one, sub_zero, ← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 : sigmoid (log 2 + log 3) = 6 / 7 := by
    rw [e2, sigmoid_log_sub_log (by norm_num) (by norm_num)]
    norm_num
  have h2 : sigmoid (log 2 - log 3) = 2 / 5 := by
    rw [sigmoid_log_sub_log (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨hpos, hlt⟩ := (averagedLogOdds_shrinks (log 2) (log 3)).1
    (log_pos (by norm_num)) (log_pos (by norm_num)).ne'
  refine ⟨h1, h2, by rw [h1, h2]; norm_num, (logOdds_sigmoid_shift.2.1 _ _).1,
    (logOdds_sigmoid_shift.2.1 _ _).2, averagedLogOdds_not_differences.1, hpos, hlt⟩

theorem shift_zero (Δ : ℝ) :
    (sigmoid (Δ + 0) + sigmoid (Δ - 0)) / 2 = sigmoid Δ ∧ averagedLogOdds Δ 0 = Δ := by
  refine ⟨by rw [add_zero, sub_zero, add_self_div_two], (averagedLogOdds_shrinks Δ 0).2.2.1⟩

theorem difference_zero (b : ℝ) :
    (sigmoid (0 + b) + sigmoid (0 - b)) / 2 = 1 / 2 ∧ averagedLogOdds 0 b = 0 := by
  have h := (average_sigmoid_shift 0 b).1
  rw [sinh_zero, zero_div, add_zero] at h
  exact ⟨h, (averagedLogOdds_shrinks 0 b).2.2.2⟩

theorem one_order_log : sigmoid (log 3 - log 2) = 3 / 5 ∧ 1 / 2 < sigmoid (log 3 - log 2) := by
  have h : sigmoid (log 3 - log 2) = 3 / 5 := by
    rw [sigmoid_log_sub_log (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h, (half_lt_sigmoid_shift_iff (log 2) (log 3)).1.mpr ?_⟩
  exact log_lt_log (by norm_num) (by norm_num)

theorem pair_of_probabilities :
    ∃! z : ℝ × ℝ, sigmoid (z.1 + z.2) = 6 / 7 ∧ sigmoid (z.1 - z.2) = 2 / 5 :=
  logOdds_sigmoid_shift.2.2 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.Analysis.SpecialFunctions.SigmoidShiftAverage
