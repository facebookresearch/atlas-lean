/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.RepetitionPenalty
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the repetition penalty

* With $\theta = 1.2$, a token of probability $0.9$ whose logit is $0$ keeps the probability $0.9$.
* With $\theta = 1.2$, a token of probability $0.9$ whose logit is $30$ gets the probability
  $9/(9 + e^5)$, which is below $0.06$.
* For the law $(0.9, 0.1)$ on two tokens and $\theta = 1.2$, some logits whose softmax is this law
  give the first token the probability $0.001$ after the penalty.

The first two examples assume logits on a finite set of tokens in which the token has the softmax
probability $0.9$ and the stated logit; the third has no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.RepetitionPenalty

open Real Cslib.MachineLearning.LanguageModels.RepetitionPenalty

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With $\theta = 1.2$, a token of probability $0.9$ whose logit is $0$ keeps the probability
$0.9$. -/
example (z : V → ℝ) (v : V) (hz : z v = 0) (hs : softmax z v = 9 / 10) :
    softmax (penalizeAt (6 / 5) z v) v = 9 / 10 := by
  rw [softmax_penalizeAt, hs, hz]
  norm_num [penalize]

/-- With $\theta = 1.2$, a token of probability $0.9$ whose logit is $30$ gets the probability
$9/(9 + e^5)$, which is below $0.06$. -/
example (z : V → ℝ) (v : V) (hz : z v = 30) (hs : softmax z v = 9 / 10) :
    softmax (penalizeAt (6 / 5) z v) v = 9 / (9 + exp 5) ∧
      softmax (penalizeAt (6 / 5) z v) v < 6 / 100 := by
  have h : softmax (penalizeAt (6 / 5) z v) v = 9 / (9 + exp 5) := by
    rw [softmax_penalizeAt, hs, hz]
    norm_num [penalize]
    field_simp
  refine ⟨h, ?_⟩
  rw [h, div_lt_iff₀ (by positivity)]
  have he : (27 / 10 : ℝ) ^ 5 < exp 5 := by
    have h1 : (27 / 10 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    calc (27 / 10 : ℝ) ^ 5 < exp 1 ^ 5 := by gcongr
      _ = exp 5 := by rw [← exp_nat_mul]; norm_num
  nlinarith

/-- For the law $(0.9, 0.1)$ on two tokens and $\theta = 1.2$, some logits whose softmax is this law
give the first token the probability $0.001$ after the penalty. -/
example : ∃ z : Fin 2 → ℝ, softmax z = ![9 / 10, 1 / 10] ∧
    softmax (penalizeAt (6 / 5) z 0) 0 = 1 / 1000 :=
  exists_softmax_penalizeAt_eq (by norm_num) (fun w => by fin_cases w <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (by norm_num) (by norm_num) (by norm_num)

end CSLibExtTest.MachineLearning.LanguageModels.RepetitionPenalty
