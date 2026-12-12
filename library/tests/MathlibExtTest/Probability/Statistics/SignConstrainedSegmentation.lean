/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SignConstrainedSegmentation
import Mathlib.Tactic.NormNum

/-! # Regression tests for sign-constrained segmentation -/

open MathlibExt.Probability.Statistics.SignConstrainedSegmentation Finset

namespace MathlibExtTest.Probability.Statistics.SignConstrainedSegmentation

-- Empty sample, a nonempty zero-total end, and a crossed pair.
example (x : ℕ → ℝ) : loss x 0 0 0 = 0 := by simp [loss]
example : loss (fun _ => 0) 2 1 2 = ⊤ := by norm_num [loss]
example : loss (fun _ => 0) 2 0 1 = ⊤ := by norm_num [loss]
example (x : ℕ → ℝ) : loss x 2 2 1 = ⊤ := by simp [loss]

private def separated {K : Type} [Zero K] [One K] [Neg K] : ℕ → K
  | 0 => 1
  | 2 => -1
  | _ => 0

-- A nonempty zero middle segment has cost zero and the optimal cuts are strictly separated.
example : loss separated 3 1 2 = 0 := by
  norm_num [loss, expect_eq_sum_div_card, sum_Ico_eq_sum_range, sum_range_succ, separated]
example : loss separated 3 1 1 = ((1 / 2 : ℝ) : EReal) := by
  norm_num [loss, expect_eq_sum_div_card, sum_Ico_eq_sum_range, sum_range_succ, separated]

-- Both ends have a nonintegral mean and nonzero residual; the middle has nonzero energy.
private def mixed : ℕ → ℝ
  | 0 | 2 => 1
  | 3 => -1
  | _ => 0

example : firstGain mixed 2 = ((1 / 2 : ℝ) : EReal) ∧
    lastGain mixed 5 3 = ((1 / 2 : ℝ) : EReal) ∧ loss mixed 5 2 3 = (2 : ℝ) := by
  norm_num [loss, firstGain, lastGain, endGain, expect_eq_sum_div_card, sum_Ico_eq_sum_range,
    sum_range_succ, mixed]

-- Ignoring the signs would fit both singleton means exactly, incorrectly giving zero.
example : loss (fun i => if i = 0 then -1 else 1) 2 1 1 = ⊤ ∧
    loss (fun i => if i = 0 then -1 else 1) 2 0 2 = (2 : ℝ) := by
  norm_num [loss, sum_Ico_eq_sum_range, sum_range_succ]

private def tied {K : Type} [Zero K] [One K] : ℕ → K
  | 0 | 3 => 1
  | _ => 0

example : firstGain tied 1 = 1 ∧ firstGain tied 4 = 1 ∧ loss tied 4 1 4 = loss tied 4 4 4 := by
  norm_num [loss, firstGain, endGain, expect_eq_sum_div_card, sum_Ico_eq_sum_range,
    sum_range_succ, tied]

end MathlibExtTest.Probability.Statistics.SignConstrainedSegmentation
