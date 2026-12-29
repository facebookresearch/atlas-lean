/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.EntropyBonusAndLength
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Entropy bonus and length: tests

* One token (`V = 1`): with equal rewards all the lengths are equally likely, and the mean length
  is `H / 2`.
* Two tokens and `H = 2`: the lengths `0, 1, 2` have the probabilities `1/7, 2/7, 4/7`.
* Five tokens and `H = 5`: the maximal length has the probability `3125/3906` and the mean length
  is `6185/1302`, at least `4.75`.
* The critical price `α log V` per token: the mean length is `H / 2`.
* `H = 0`: the only answer is empty.
* The maximizer for two answers with rewards `0` and `log 2`.
* The chain rule for a policy that tosses a fair coin at each step.
-/

namespace CSLibExtTest.MachineLearning.EntropyBonusAndLengthTests

open Finset Real Cslib.MachineLearning.EntropyBonusAndLength

/-! ### One token -/

-- With one token and equal rewards every length up to `H` has the probability `1 / (H + 1)`.
example (H : ℕ) (α r : ℝ) (l : ℕ) (hl : l ≤ H) :
    ∑ y : Answer 1 H with answerLength y = l,
      softmax (fun y => (r - 0 * answerLength y) / α) y = 1 / (H + 1) := by
  rw [(lengthLaw_softmax 1 H α r 0).1 l hl]
  simp

-- With one token the price `0` is the critical price, and the mean length is `H / 2`.
example (H : ℕ) {α : ℝ} (hα : 0 < α) (r : ℝ) :
    ∑ y : Answer 1 H, softmax (fun y => (r - 0 * answerLength y) / α) y * answerLength y =
      H / 2 :=
  ((meanLength_price le_rfl H hα r 0).2.1 (by simp)).2

/-! ### Two tokens and `H = 2` -/

-- The lengths `0, 1, 2` have the probabilities `1/7, 2/7, 4/7`.
example (α r : ℝ) :
    ∑ y : Answer 2 2 with answerLength y = 0,
        softmax (fun y => (r - 0 * answerLength y) / α) y = 1 / 7 ∧
      ∑ y : Answer 2 2 with answerLength y = 1,
        softmax (fun y => (r - 0 * answerLength y) / α) y = 2 / 7 ∧
      ∑ y : Answer 2 2 with answerLength y = 2,
        softmax (fun y => (r - 0 * answerLength y) / α) y = 4 / 7 := by
  have h := (lengthLaw_softmax 2 2 α r 0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [h 0 (by norm_num)]
    norm_num [sum_range_succ]
  · rw [h 1 (by norm_num)]
    norm_num [sum_range_succ]
  · rw [h 2 le_rfl]
    norm_num [sum_range_succ]

/-! ### Five tokens and `H = 5` -/

-- The maximal length has the probability `3125/3906`, above `1 - 1/5`.
example (α r : ℝ) :
    ∑ y : Answer 5 5 with answerLength y = 5,
        softmax (fun y => (r - 0 * answerLength y) / α) y = 3125 / 3906 ∧
      1 - 1 / (5 : ℝ) < 3125 / 3906 := by
  refine ⟨?_, by norm_num⟩
  rw [(lengthLaw_softmax 5 5 α r 0).1 5 le_rfl]
  norm_num [sum_range_succ]

-- The mean length is `6185/1302`, at least `5 - 1/4`.
example (α r : ℝ) :
    ∑ y : Answer 5 5, softmax (fun y => (r - 0 * answerLength y) / α) y * answerLength y =
      6185 / 1302 ∧ (5 : ℝ) - 1 / (5 - 1) ≤ 6185 / 1302 := by
  refine ⟨?_, by norm_num⟩
  rw [(lengthLaw_softmax 5 5 α r 0).2]
  norm_num [sum_range_succ]

-- The bounds of the statement for equal rewards, with every hypothesis.
example (α r : ℝ) :
    1 - 1 / (5 : ℝ) < ∑ y : Answer 5 5 with answerLength y = 5,
      softmax (fun _ : Answer 5 5 => r / α) y :=
  (equal_rewards_long (by norm_num) 5 α r).2.1

/-! ### The critical price -/

-- At the price `α log 3` per token, with three tokens and `H = 4`, the mean length is `2`.
example {α : ℝ} (hα : 0 < α) (r : ℝ) :
    ∑ y : Answer 3 4, softmax (fun y => (r - α * log 3 * answerLength y) / α) y *
      answerLength y = 2 := by
  rw [((meanLength_price (by norm_num) 4 hα r (α * log 3)).2.1 (by norm_num)).2]
  norm_num

-- Above the critical price the mean length stays below `z / (1 - z)`.
example {α : ℝ} (hα : 0 < α) (r : ℝ) (H : ℕ) :
    ∑ y : Answer 3 H, softmax (fun y => (r - 2 * α * log 3 * answerLength y) / α) y *
      answerLength y < 3 * exp (-(2 * α * log 3) / α) / (1 - 3 * exp (-(2 * α * log 3) / α)) := by
  have h3 : (0 : ℝ) < log 3 := log_pos (by norm_num)
  exact_mod_cast (meanLength_price (V := 3) (by norm_num) H hα r (2 * α * log 3)).1
    (by push_cast; nlinarith)

/-! ### No token -/

-- With `H = 0` the only answer is empty: its length has the probability `1` and the mean `0`.
example (V : ℕ) (α r c : ℝ) :
    ∑ y : Answer V 0 with answerLength y = 0,
        softmax (fun y => (r - c * answerLength y) / α) y = 1 ∧
      ∑ y : Answer V 0, softmax (fun y => (r - c * answerLength y) / α) y * answerLength y =
        0 := by
  obtain ⟨h1, h2⟩ := lengthLaw_softmax V 0 α r c
  refine ⟨?_, ?_⟩
  · rw [h1 0 le_rfl]
    simp
  · rw [h2]
    simp

/-! ### The maximizer -/

-- Two answers with rewards `0` and `log 2`: the uniform law does no better than the softmax law,
-- which is not uniform.
example : bonusObjective 1 ![0, log 2] (fun _ => 1 / 2) ≤
    bonusObjective 1 ![0, log 2] (softmax fun y => ![0, log 2] y / 1) :=
  (softmax_maximizes_bonusObjective one_pos ![0, log 2] (fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num)).1

/-! ### The chain rule -/

-- For a policy that tosses a fair coin at each step, the chain rule over three tokens.
example : ∑ o, negMulLog (Cslib.MachineLearning.TokenLevelKL.seqLaw
      (fun _ _ => PMF.uniformFintype Bool) 3 o).toReal =
    ∑ t ∈ range 3, ∑ h : Fin t → Bool,
      (Cslib.MachineLearning.TokenLevelKL.seqLaw
        (fun _ _ => PMF.uniformFintype Bool) t h).toReal *
        ∑ w, negMulLog (PMF.uniformFintype Bool w).toReal :=
  entropy_seqLaw_eq_sum _ 3

end CSLibExtTest.MachineLearning.EntropyBonusAndLengthTests
