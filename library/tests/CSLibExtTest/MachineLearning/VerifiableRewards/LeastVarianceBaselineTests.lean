/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.LeastVarianceBaseline
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the constant baseline of least variance for a softmax policy

* For the logits $(\log 2, 0, 0)$, whose softmax law is $(1/2, 1/4, 1/4)$, and the rewards
  $(0, 1, 0)$, the baseline of least variance is $7/20$, while the mean reward is $1/4$.
* For the logits $(0, \log 3)$, whose softmax law is $(1/4, 3/4)$, and the rewards $(1, 0)$, the
  baseline of least variance is $3/4$, and the mean baseline $1/4$ leaves the variance $3/32$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.LeastVarianceBaseline

open Real Finset Cslib.MachineLearning.RejectionSamplingAndBaseline
open Cslib.MachineLearning.VerifiableRewards.LeastVarianceBaseline
open scoped Gradient

-- the softmax family on a finite set, as laws at the single prompt
private noncomputable def softmaxFamily (n : ℕ) (θ : EuclideanSpace ℝ (Fin (n + 1))) (_ : Unit) :
    PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (softmax (WithLp.ofLp θ) y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (softmax_pos _ y).le, sum_softmax,
      ENNReal.ofReal_one])

-- its probabilities are the softmax of the logits
private theorem softmaxFamily_toReal (n : ℕ) (θ : EuclideanSpace ℝ (Fin (n + 1))) (y) :
    (softmaxFamily n θ () y).toReal = softmax (WithLp.ofLp θ) y := by
  simp [softmaxFamily, ENNReal.toReal_ofReal (softmax_pos _ y).le]

-- the softmax law of the logits `(log 2, 0, 0)`
private theorem softmax_three : softmax ![log 2, 0, 0] = ![1 / 2, 1 / 4, 1 / 4] := by
  funext i
  simp only [softmax, Fin.sum_univ_three]
  fin_cases i <;> simp [exp_log] <;> norm_num

-- the softmax law of the logits `(0, log 3)`
private theorem softmax_two : softmax ![0, log 3] = ![1 / 4, 3 / 4] := by
  funext i
  simp only [softmax, Fin.sum_univ_two]
  fin_cases i <;> simp [exp_log] <;> norm_num

/-- For the logits $(\log 2, 0, 0)$, whose softmax law is $(1/2, 1/4, 1/4)$, and the rewards
$(0, 1, 0)$, the baseline of least variance is $7/20$, while the mean reward is $1/4$. -/
example : optimalBaseline (softmaxFamily 2) (fun _ => ![0, 1, 0]) ()
      (WithLp.toLp 2 ![log 2, 0, 0]) = 7 / 20 ∧
    ∑ y, (softmaxFamily 2 (WithLp.toLp 2 ![log 2, 0, 0]) () y).toReal *
      (![0, 1, 0] : Fin 3 → ℝ) y = 1 / 4 := by
  have hp := fun θ y => softmaxFamily_toReal 2 θ y
  refine ⟨?_, ?_⟩
  · rw [(optimalBaseline_softmax (x := ()) hp _ _).2.2, WithLp.ofLp_toLp, softmax_three]
    simp [Fin.sum_univ_three]
    norm_num
  · simp only [hp]
    rw [softmax_three, Fin.sum_univ_three]
    norm_num

/-- For the logits $(0, \log 3)$, whose softmax law is $(1/4, 3/4)$, and the rewards $(1, 0)$, the
baseline of least variance is $3/4$, and the mean baseline $1/4$ leaves the variance $3/32$. -/
example : optimalBaseline (softmaxFamily 1) (fun _ => ![1, 0]) () (WithLp.toLp 2 ![0, log 3]) =
      3 / 4 ∧
    ∑ y, (softmaxFamily 1 (WithLp.toLp 2 ![0, log 3]) () y).toReal *
      ‖((![1, 0] : Fin 2 → ℝ) y - 1 / 4) •
          score (softmaxFamily 1) () (WithLp.toLp 2 ![0, log 3]) y -
        ∇ (fun θ' => ∑ y, (softmaxFamily 1 θ' () y).toReal * (![1, 0] : Fin 2 → ℝ) y)
          (WithLp.toLp 2 ![0, log 3])‖ ^ 2 = 3 / 32 := by
  have hp := fun θ y => softmaxFamily_toReal 1 θ y
  obtain ⟨h1, -, h3⟩ := two_answers (x := ()) hp (fun _ => ![1, 0]) (WithLp.toLp 2 ![0, log 3])
  have e : ∑ w, (softmaxFamily 1 (WithLp.toLp 2 ![0, log 3]) () w).toReal *
      (![1, 0] : Fin 2 → ℝ) w = 1 / 4 := by
    simp only [hp]
    rw [softmax_two, Fin.sum_univ_two]; norm_num
  refine ⟨?_, ?_⟩
  · rw [h1, WithLp.ofLp_toLp, softmax_two]; norm_num
  · rw [← e, h3, WithLp.ofLp_toLp, softmax_two]; norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.LeastVarianceBaseline
