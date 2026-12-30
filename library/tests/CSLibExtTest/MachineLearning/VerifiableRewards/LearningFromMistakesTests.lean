/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.LearningFromMistakes
import Mathlib.Tactic.NormNum

/-!
# Tests for sampled policy gradient with a baseline on two answers

* Baseline `b = 1/2` and equal logits (log-odds `0`, probability `1/2`): after either answer the
  log-odds are `η/2`, and the expected change is `2η (1/2)(1/2) = η/2`.
* Step `η = 2` and `b = 1/2` (`ηb = 1`) from the odds `x₀ = 1/2`: whatever the outcomes, at most
  `⌈(2 - 1)(1 + 1)⌉ = 2` wrong answers at odds below `1`, and at most `2 · 2 + 0 + 2 = 6` by the
  second bound.
* Step `η = 1`, `b = 1/2`, odds `1` at the start: one attempt gives `1/2` wrong answers on
  average, below `log(1 + (2e - 1))`.
-/

open Real

namespace Cslib.MachineLearning.VerifiableRewards.LearningFromMistakes

-- With `b = 1/2` and log-odds `0`, both outcomes give the log-odds `η/2`.
example (η : ℝ) : afterRight η (1 / 2) 0 = η / 2 ∧ afterWrong η (1 / 2) 0 = η / 2 := by
  simp only [afterRight, afterWrong, sigmoid_zero]
  constructor <;> ring

-- From equal logits, the difference of the logits after a right answer is `η/2`.
example (η : ℝ) :
    logitStep η (1 / 2) 1 (fun _ ↦ 0) 1 - logitStep η (1 / 2) 1 (fun _ ↦ 0) 0 = η / 2 := by
  rw [(logitStep_spec η (1 / 2) (fun _ ↦ 0)).2.1]
  simp only [sub_self, afterRight, sigmoid_zero]
  ring

-- The expected change of the log-odds from `0` is `η/2`.
example (η : ℝ) : sigmoid 0 * (afterRight η (1 / 2) 0 - 0) +
    (1 - sigmoid 0) * (afterWrong η (1 / 2) 0 - 0) = η / 2 := by
  rw [(logitStep_spec η (1 / 2) (fun _ ↦ 0)).2.2.2.2 0, sigmoid_zero]
  ring

-- Step `2`, baseline `1/2`, odds `1/2`: at most two wrong answers at odds below `1`, whatever the
-- outcomes.
example (ω : ℕ → Bool) (T : ℕ) : mistakesBelow 2 (1 / 2) (-log 2) ω T ≤ 2 := by
  have h := (mistakesBelow_le (η := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (-log 2) ω T).1
  rw [neg_neg, exp_log (by norm_num)] at h
  norm_num at h
  exact h

-- The second bound in the same case: at most `6`.
example (ω : ℕ → Bool) (T : ℕ) : (mistakesBelow 2 (1 / 2) (-log 2) ω T : ℝ) ≤ 6 := by
  have h := (mistakesBelow_le (η := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (-log 2) ω T).2 (by norm_num)
  rw [neg_neg, exp_log (by norm_num)] at h
  norm_num at h
  exact_mod_cast h

-- One attempt from odds `1`: `1/2` wrong answers on average, at most `log (1 + (2e - 1))`.
example : expectedMistakes 1 (1 / 2) 1 0 = 1 / 2 ∧
    expectedMistakes 1 (1 / 2) 1 0 ≤ log (1 + (2 * exp 1 - 1)) := by
  have h1 : expectedMistakes 1 (1 / 2) 1 0 = 1 / 2 := by
    simp only [expectedMistakes, sigmoid_zero]; norm_num
  refine ⟨h1, ?_⟩
  have h := (expectedMistakes_le (η := 1) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    le_rfl 1).2
  norm_num at h
  have e : (1 : ℝ) + (2 * exp 1 - 1) = exp 1 + exp 1 := by ring
  rw [e]
  exact h

end Cslib.MachineLearning.VerifiableRewards.LearningFromMistakes
