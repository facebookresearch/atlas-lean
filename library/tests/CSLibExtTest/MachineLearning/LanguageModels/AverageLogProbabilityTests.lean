/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LanguageModels.AverageLogProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for choosing an answer by its average log-probability

* `4` tokens of probability `1/2` with the exponents `0`, `1/2` and `1`: the scores are
  `4 log(1/2)`, `2 log(1/2)` and `log(1/2)`.
* An answer whose tokens all have probability `1`: score `0` for every exponent.
* One token of probability `1/2` followed by `m` tokens of probability `1` has an average
  log-probability above `-(log 2)/10` exactly when `m ≥ 10`.
* The two orders of the example: the sum prefers two tokens of probability `1/2`, the average six
  tokens of probability `7/10`.

Every hypothesis of the statements is proved.
-/

open Real Cslib.MachineLearning.LanguageModels.AverageLogProbability

namespace CSLibExtTest.MachineLearning.LanguageModels.AverageLogProbability

/-- **Three exponents.** For $4$ tokens of probability $1/2$, the score with the exponent $0$ is
$4\log(1/2)$, with the exponent $1/2$ it is $2\log(1/2)$, and with the exponent $1$ it is
$\log(1/2)$. -/
theorem three_exponents :
    lengthScore 0 (List.replicate 4 (1 / 2)) = 4 * log (1 / 2) ∧
      lengthScore (1 / 2) (List.replicate 4 (1 / 2)) = 2 * log (1 / 2) ∧
      lengthScore 1 (List.replicate 4 (1 / 2)) = log (1 / 2) := by
  have hL : logProb (List.replicate 4 (1 / 2)) = 4 * log (1 / 2) := by
    simp [logProb]; ring
  have h4 : ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
    norm_num
  refine ⟨by rw [lengthScore, hL, rpow_zero, div_one], ?_, ?_⟩
  · simp only [lengthScore, hL, List.length_replicate]
    rw [h4]
    ring
  · simp only [lengthScore, hL, List.length_replicate, rpow_one]
    push_cast
    ring

/-- **A sure answer.** For an answer of $n$ tokens that all have probability $1$, the sum of the
logarithms is $0$ and the score is $0$ for every exponent $\alpha$. -/
theorem sure_answer (n : ℕ) (α : ℝ) :
    logProb (List.replicate n 1) = 0 ∧ lengthScore α (List.replicate n 1) = 0 := by
  have h : logProb (List.replicate n 1) = 0 := by simp [logProb]
  exact ⟨h, by rw [lengthScore, h, zero_div]⟩

/-- **How many sure tokens.** One token of probability $1/2$ followed by $m$ tokens of
probability $1$ has an average log-probability above $-(\log 2)/10$ exactly when $m \ge 10$. -/
theorem ten_sure_tokens (m : ℕ) :
    -(log 2 / 10) < lengthScore 1 ([1 / 2] ++ List.replicate m 1) ↔ 10 ≤ m := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [(filler (p := [1 / 2]) (by simp) one_pos).2.2.2 (log 2 / 10) m (by positivity)]
  have hL : logProb [1 / 2] = -log 2 := by simp [logProb]
  rw [hL, rpow_one]
  push_cast
  rw [neg_neg, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlog.ne']
  simp only [List.length_singleton, Nat.cast_one]
  constructor
  · intro h
    have : (10 : ℝ) < 1 + m := by linarith
    exact_mod_cast (show (9 : ℝ) < m by linarith)
  · intro h
    have : (10 : ℝ) ≤ m := by exact_mod_cast h
    linarith

/-- **The two orders of the example.** Of two tokens of probability $1/2$ and six tokens of
probability $7/10$, the sum of the log-probabilities prefers the first answer and their average
the second. -/
theorem sum_and_average_disagree :
    logProb (List.replicate 6 (7 / 10)) < logProb [1 / 2, 1 / 2] ∧
      lengthScore 1 [1 / 2, 1 / 2] < lengthScore 1 (List.replicate 6 (7 / 10)) :=
  ⟨two_orders.1, two_orders.2.1⟩

end CSLibExtTest.MachineLearning.LanguageModels.AverageLogProbability
