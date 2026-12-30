/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PreferenceGames.ConsistentVerdicts
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for consistent verdicts

* No bias: the first place wins half of the inconsistent verdicts.
* Equal scores: the first answer wins half of the consistent verdicts.
* `D = log 2` and `b = log 3`: the four outcomes have the probabilities `12/35`, `3/35`, `18/35`
  and `2/35`, and the first place wins `9/10` of the inconsistent verdicts.
* `D = log 2` and a bias `log 3` or `-log 3` with probability `1/2` each: both win rates are
  `22/35`, their mean log-odds are `log (22/13) < log 2`, and the consistent verdicts still give
  `4/5 = σ(2 log 2)`.
* Three answers of scores `0`, `1`, `2` and a bias `1` or `3` with probability `1/2` each: the
  consistent verdicts follow the Bradley–Terry model with the scores `0`, `2`, `4`.

Every hypothesis of the statements is proved.
-/

open Finset Real Cslib.MachineLearning Cslib.MachineLearning.ConsistentVerdicts

namespace CSLibExtTest.MachineLearning.PreferenceGames.ConsistentVerdicts

/-! ### No bias and equal scores -/

/-- **No bias.** Without bias the first place wins half of the inconsistent verdicts. -/
theorem no_bias (D : ℝ) :
    sigmoid (D + 0) * (1 - sigmoid (D - 0)) /
        (sigmoid (D + 0) * (1 - sigmoid (D - 0)) + (1 - sigmoid (D + 0)) * sigmoid (D - 0)) =
      1 / 2 := by
  rw [(consistent_verdicts D 0).2.2.1, mul_zero, sigmoid_zero]
  norm_num

/-- **Equal scores.** For two answers of equal scores the first answer wins half of the consistent
verdicts. -/
theorem equal_scores (b : ℝ) :
    sigmoid (0 + b) * sigmoid (0 - b) /
        (sigmoid (0 + b) * sigmoid (0 - b) + (1 - sigmoid (0 + b)) * (1 - sigmoid (0 - b))) =
      1 / 2 := by
  rw [(consistent_verdicts 0 b).2.1, mul_zero, sigmoid_zero]
  norm_num

/-! ### Numbers -/

-- The exponentials of `±log 2` and `±log 3`.
private lemma exps : exp (log 2) = 2 ∧ exp (-log 2) = 1 / 2 ∧ exp (log 3) = 3 ∧
    exp (-log 3) = 1 / 3 := by
  refine ⟨exp_log (by norm_num), ?_, exp_log (by norm_num), ?_⟩ <;>
    rw [exp_neg, exp_log (by norm_num)] <;> norm_num

/-- **The four outcomes.** For `D = log 2` and `b = log 3`, the first answer wins twice with
probability `12/35`, the second answer twice with `3/35`, the first place twice with `18/35` and
the second place twice with `2/35`; the first place wins `9/10` of the inconsistent verdicts. -/
theorem four_outcomes_example :
    sigmoid (log 2 + log 3) * sigmoid (log 2 - log 3) = 12 / 35 ∧
      (1 - sigmoid (log 2 + log 3)) * (1 - sigmoid (log 2 - log 3)) = 3 / 35 ∧
      sigmoid (log 2 + log 3) * (1 - sigmoid (log 2 - log 3)) = 18 / 35 ∧
      (1 - sigmoid (log 2 + log 3)) * sigmoid (log 2 - log 3) = 2 / 35 ∧
      sigmoid (log 2 + log 3) * (1 - sigmoid (log 2 - log 3)) /
          (sigmoid (log 2 + log 3) * (1 - sigmoid (log 2 - log 3)) +
            (1 - sigmoid (log 2 + log 3)) * sigmoid (log 2 - log 3)) = 9 / 10 := by
  obtain ⟨h1, h2, h3, h4⟩ := four_outcomes (log 2) (log 3)
  obtain ⟨e1, e2, e3, e4⟩ := exps
  rw [e1, e2, e3, e4] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num
  · rw [h3, h4]; norm_num

/-! ### A random bias -/

-- The two probabilities for `D = log 2` and `b = log 3`.
private lemma sigmoid_log_six : sigmoid (log 2 + log 3) = 6 / 7 := by
  have : log 2 + log 3 = log 6 - log 1 := by
    rw [log_one, sub_zero, ← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [this, sigmoid_log_sub_log (by norm_num) (by norm_num)]
  norm_num

private lemma sigmoid_log_two_thirds : sigmoid (log 2 - log 3) = 2 / 5 := by
  rw [sigmoid_log_sub_log (by norm_num) (by norm_num)]
  norm_num

private lemma sigmoid_two_mul_log_two : sigmoid (2 * log 2) = 4 / 5 := by
  have : 2 * log 2 = log 4 - log 1 := by
    rw [log_one, sub_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [this, sigmoid_log_sub_log (by norm_num) (by norm_num)]
  norm_num

/-- **A random bias.** For `D = log 2` and a bias `log 3` or `-log 3` with probability `1/2` each,
both win rates are `22/35`, their mean log-odds are `log (22/13)`, smaller than `log 2`, and the
first answer wins `4/5` of the consistent verdicts. -/
theorem random_bias_example :
    ∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 + ![log 3, -log 3] x) = 22 / 35 ∧
      ∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 - ![log 3, -log 3] x) = 22 / 35 ∧
      meanLogOdds (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 + ![log 3, -log 3] x))
        (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 - ![log 3, -log 3] x)) =
        log (22 / 13) ∧
      meanLogOdds (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 + ![log 3, -log 3] x))
        (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 - ![log 3, -log 3] x)) <
        log 2 ∧
      (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x *
          (sigmoid (log 2 + ![log 3, -log 3] x) * sigmoid (log 2 - ![log 3, -log 3] x))) /
        (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x *
          (sigmoid (log 2 + ![log 3, -log 3] x) * sigmoid (log 2 - ![log 3, -log 3] x) +
            (1 - sigmoid (log 2 + ![log 3, -log 3] x)) *
              (1 - sigmoid (log 2 - ![log 3, -log 3] x)))) = 4 / 5 := by
  have hω : ∀ x : Fin 2, (0 : ℝ) ≤ (fun _ => 1 / 2) x := fun _ => by norm_num
  have hω1 : ∑ x : Fin 2, (fun _ => (1 / 2 : ℝ)) x = 1 := by norm_num
  obtain ⟨hcons, hpos, -, hiff⟩ := random_bias hω hω1 (log 2) ![log 3, -log 3]
  have e1 : log 2 + -log 3 = log 2 - log 3 := by ring
  have e2 : log 2 - -log 3 = log 2 + log 3 := by ring
  have hF₁ : ∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 + ![log 3, -log 3] x) =
      22 / 35 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e1, sigmoid_log_six, sigmoid_log_two_thirds]
    norm_num
  have hF₂ : ∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x * sigmoid (log 2 - ![log 3, -log 3] x) =
      22 / 35 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e2, sigmoid_log_six, sigmoid_log_two_thirds]
    norm_num
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hL : meanLogOdds (22 / 35) (22 / 35) = log (22 / 13) := by
    rw [meanLogOdds]
    norm_num
  refine ⟨hF₁, hF₂, by rw [hF₁, hF₂, hL], ?_, ?_⟩
  · refine lt_of_le_of_ne (hpos h2.le).2 fun heq => ?_
    rcases hiff.1 heq with h0 | hall
    · exact h2.ne' h0
    · have := hall 0 1 (by norm_num) (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
  · rw [hcons, sigmoid_two_mul_log_two]

/-! ### Three answers -/

/-- **Three answers.** For the scores `0`, `1`, `2` and a bias `1` or `3` for the first place, with
probability `1/2` each and the same in every pair, the consistent verdicts between the answers of
scores `2` and `0` give the Bradley–Terry probability `σ(4)` of the doubled scores. -/
theorem three_answers :
    (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x *
        (sigmoid (![0, 1, 2] 2 - ![0, 1, 2] 0 + ![1, 3] x) *
          (1 - sigmoid (![0, 1, 2] 0 - ![0, 1, 2] 2 + ![1, 3] x)))) /
      (∑ x, (fun _ : Fin 2 => (1 / 2 : ℝ)) x *
        (sigmoid (![0, 1, 2] 2 - ![0, 1, 2] 0 + ![1, 3] x) *
            (1 - sigmoid (![0, 1, 2] 0 - ![0, 1, 2] 2 + ![1, 3] x)) +
          (1 - sigmoid (![0, 1, 2] 2 - ![0, 1, 2] 0 + ![1, 3] x)) *
            sigmoid (![0, 1, 2] 0 - ![0, 1, 2] 2 + ![1, 3] x))) = sigmoid 4 := by
  have h := consistent_verdicts_scores (ι := Fin 3) (X := Fin 2) (ω := fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num) ![0, 1, 2] (fun x _ _ => ![1, 3] x)
    (fun _ _ _ => rfl) 2 0
  rw [h, bradleyTerry_eq_sigmoid]
  norm_num

end CSLibExtTest.MachineLearning.PreferenceGames.ConsistentVerdicts
