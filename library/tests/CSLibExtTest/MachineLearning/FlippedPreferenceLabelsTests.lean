/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.FlippedPreferenceLabels
import Mathlib.Tactic

/-!
# Tests for flipped preference labels

* `flippedProb_quarter`, `fittedDiff_quarter`: with a quarter of the labels flipped and the true
  difference `log 3` (a clean preference of `3/4`), the observed preference is `5/8` and the fitted
  difference is `log (5/3)`, smaller than `log 3`.
* `fittedDiff_zero_eps`: with no flipped labels the fitted difference is the true one.
* `fittedDiff_quarter_two`, `three_answers`: with three answers of rewards `0`, `log 3` and
  `2 log 3`, the fitted difference of the extreme pair is `log (7/3)`, smaller than the sum
  `2 log (5/3) = log (25/9)` of the two others, and no reward fits all the pairs.
-/

open Real Cslib.MachineLearning.FlippedPreferenceLabels

namespace CSLibExtTest.MachineLearning.FlippedPreferenceLabels

theorem sigmoid_log_three : sigmoid (log 3) = 3 / 4 := by
  rw [sigmoid_def, exp_neg, exp_log (by norm_num)]
  norm_num

theorem flippedProb_quarter : flippedProb (1 / 4) (log 3) = 5 / 8 := by
  rw [flippedProb, sigmoid_log_three]
  norm_num

theorem fittedDiff_quarter : fittedDiff (1 / 4) (log 3) = log (5 / 3) ∧ log (5 / 3) < log 3 := by
  refine ⟨?_, log_lt_log (by norm_num) (by norm_num)⟩
  rw [fittedDiff, exp_log (by norm_num)]
  norm_num

theorem fittedDiff_zero_eps (θ : ℝ) : fittedDiff 0 θ = θ := by
  simp [fittedDiff]

theorem fittedDiff_quarter_two :
    fittedDiff (1 / 4) (2 * log 3) = log (7 / 3) ∧
      fittedDiff (1 / 4) (2 * log 3) < fittedDiff (1 / 4) (log 3) + fittedDiff (1 / 4) (log 3) := by
  have h9 : exp (2 * log 3) = 9 := by
    rw [mul_comm, exp_mul, exp_log (by norm_num)]
    norm_num
  have h7 : fittedDiff (1 / 4) (2 * log 3) = log (7 / 3) := by
    rw [fittedDiff, h9]
    norm_num
  refine ⟨h7, ?_⟩
  rw [h7, fittedDiff_quarter.1, ← log_mul (by norm_num) (by norm_num)]
  exact log_lt_log (by norm_num) (by norm_num)

-- The rewards `0`, `log 3` and `2 log 3` of three answers.
noncomputable def threeRewards : Fin 3 → ℝ := ![0, log 3, 2 * log 3]

theorem three_answers :
    ¬ ∃ r' : Fin 3 → ℝ, ∀ y y',
      r' y - r' y' = fittedDiff (1 / 4) (threeRewards y - threeRewards y') := by
  rw [no_reward_fits_flipped_labels (by norm_num) (by norm_num)]
  rintro ⟨a, b, hab⟩
  have hl : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have h0 := hab 0
  have h1 := hab 1
  have h2 := hab 2
  simp only [threeRewards, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

end CSLibExtTest.MachineLearning.FlippedPreferenceLabels
