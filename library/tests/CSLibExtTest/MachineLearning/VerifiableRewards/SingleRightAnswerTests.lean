/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.SingleRightAnswer

/-!
# Tests for policy gradients with several right answers

Three answers, the first two right and the third wrong, with initial probabilities $(1/2, 1/4, 1/4)$
(logits $(\log 2, 0, 0)$), so the total initial probability of success is $3/4$. All limits below
use a positive constant step.

* One step of the exact policy gradient adds $\eta (1/8, 1/16, -3/16)$ to the logits.
* Under the exact policy gradient, the probability of the first answer tends to $1$.
* Under natural policy gradient, the probabilities tend to $(2/3, 1/3, 0)$.

With four answers, the first three right, and initial probabilities $(3/8, 3/8, 1/8, 1/8)$,
exact policy gradient drives the probabilities to $(1/2, 1/2, 0, 0)$.
-/

open Real Finset Filter Topology Cslib.MachineLearning.VerifiableRewards.SingleRightAnswer
open Cslib.MachineLearning.SoftmaxBandit (objective)

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SingleRightAnswer

/-- The rewards: the first two answers are right. -/
noncomputable def rew : Fin 3 → ℝ := ![1, 1, 0]

/-- The initial logits `(log 2, 0, 0)`. -/
noncomputable def logits : Fin 3 → ℝ := ![Real.log 2, 0, 0]

/-- The initial probabilities are `(1/2, 1/4, 1/4)`. -/
theorem softmax_logits : softmax logits = ![1 / 2, 1 / 4, 1 / 4] := by
  have hS : ∑ j, exp (logits j) = 4 := by
    simp only [Fin.sum_univ_three, logits]
    norm_num [exp_log]
  funext y
  fin_cases y <;> simp only [softmax, hS] <;> norm_num [logits, exp_log]

/-- The initial probability of success is `3/4`. -/
theorem objective_logits : objective 0 rew logits = 3 / 4 := by
  have h : objective 0 rew logits = ∑ y, softmax logits y * rew y := by
    simp [objective, Cslib.MachineLearning.SoftmaxBandit.regularizedValue]
  rw [h, softmax_logits, Fin.sum_univ_three]
  norm_num [rew]

/-- **One step.** The exact policy gradient adds $\eta (1/8, 1/16, -3/16)$ to the logits. -/
theorem one_step (η : ℝ) :
    pg η rew logits 1 = fun y => logits y + η * ![1 / 8, 1 / 16, -3 / 16] y := by
  funext y
  have h : pg η rew logits 1 y = logits y +
      η * (softmax logits y * (rew y - objective 0 rew logits)) := by
    simp [pg, Cslib.MachineLearning.SoftmaxBandit.gradient]
  rw [h, objective_logits, softmax_logits]
  fin_cases y <;> norm_num [rew]

/-- **Concentration on one right answer for a positive step.** Under the exact policy gradient with
any step $\eta > 0$, the probability of the first answer tends to $1$. -/
theorem first_answer_wins {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t => softmax (pg η rew logits t) 0) atTop (𝓝 1) := by
  have hr : ∀ z, rew z = 0 ∨ rew z = 1 := fun z => by fin_cases z <;> simp [rew]
  have hmax : ∀ z, rew z = 1 → softmax logits z ≤ softmax logits 0 := fun z _ => by
    rw [softmax_logits]
    fin_cases z <;> norm_num
  refine ((pg_limit hη hr ⟨2, by simp [rew]⟩ (by simp [rew]) hmax).2 fun z hz h1 => ?_).1
  rw [softmax_logits]
  fin_cases z
  · exact absurd rfl hz
  · norm_num
  · simp [rew] at h1

/-- **Both right answers retain positive limiting probability under natural policy gradient with a
positive step.** Under natural policy gradient with the probability of a right answer as baseline
and any step $\eta > 0$, the probabilities tend to $(2/3, 1/3, 0)$. -/
theorem npg_limits {η : ℝ} (hη : 0 < η) (y : Fin 3) :
    Tendsto (fun t => softmax (npg η rew logits (fun _ θ => objective 0 rew θ) t) y) atTop
      (𝓝 (![2 / 3, 1 / 3, 0] y)) := by
  have hr : ∀ z, rew z = 0 ∨ rew z = 1 := fun z => by fin_cases z <;> simp [rew]
  have h := npg_limit hη hr (θ₀ := logits) ⟨0, by simp [rew]⟩ (fun _ θ => objective 0 rew θ) y
  convert h using 2
  rw [softmax_logits, objective_logits]
  fin_cases y <;> norm_num [rew]

/-- The rewards of the example with a tie: the first three answers are right. -/
noncomputable def rew4 : Fin 4 → ℝ := ![1, 1, 1, 0]

/-- The initial logits `(log 3, log 3, 0, 0)` of the example with a tie. -/
noncomputable def logits4 : Fin 4 → ℝ := ![Real.log 3, Real.log 3, 0, 0]

/-- The initial probabilities of the example with a tie are `(3/8, 3/8, 1/8, 1/8)`. -/
theorem softmax_logits4 : softmax logits4 = ![3 / 8, 3 / 8, 1 / 8, 1 / 8] := by
  have hS : ∑ j, exp (logits4 j) = 8 := by
    simp only [Fin.sum_univ_four, logits4]
    norm_num [exp_log]
  funext y
  fin_cases y <;> simp only [softmax, hS] <;> norm_num [logits4, exp_log]

/-- **A tie at the top.** With three right answers of initial probabilities
$(3/8, 3/8, 1/8)$ and one wrong answer of probability $1/8$, exact policy gradient with any step
$\eta > 0$ drives the probabilities to $(1/2, 1/2, 0, 0)$. -/
theorem tie_limits {η : ℝ} (hη : 0 < η) (y : Fin 4) :
    Tendsto (fun t => softmax (pg η rew4 logits4 t) y) atTop
      (𝓝 (![1 / 2, 1 / 2, 0, 0] y)) := by
  have hr : ∀ z, rew4 z = 0 ∨ rew4 z = 1 := fun z => by fin_cases z <;> simp [rew4]
  have hmax : ∀ z, rew4 z = 1 → softmax logits4 z ≤ softmax logits4 0 := fun z _ => by
    rw [softmax_logits4]
    fin_cases z <;> norm_num
  have hM : (univ.filter fun z => rew4 z = 1 ∧ softmax logits4 z = softmax logits4 0) =
      {0, 1} := by
    ext z
    rw [softmax_logits4]
    fin_cases z <;> norm_num [rew4]
  have h := (pg_limit hη hr ⟨3, by simp [rew4]⟩ (by simp [rew4]) hmax).1 y
  rw [hM] at h
  convert h using 2
  rw [softmax_logits4]
  fin_cases y <;> norm_num [rew4]

end CSLibExtTest.MachineLearning.VerifiableRewards.SingleRightAnswer
