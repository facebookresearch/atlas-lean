/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.ChoiceBetweenEqualAnswers

/-!
# A choice between two equally good answers: examples

Exact steps of the chain of log-odds, with a reward whose law does not depend on the answer:

* from equal log-odds, with the steps `1` and `-1` equally likely: the mean after one step, the
  second moment `1/4` after one step, and the account of the noise after two steps;
* with a sure step `1`: the second moment `1/4` after one step;
* with every step `0`, a baseline equal to a sure reward: the log-odds never move;
* the softmax probability of the first answer as the logistic function of the log-odds, at logits
  `log 3` and `0`.
-/

namespace CSLibExtTest.MachineLearning.ChoiceBetweenEqualAnswers

open Finset Real Cslib.MachineLearning.ChoiceBetweenEqualAnswers

-- Two equally likely steps `1` and `-1`.
@[nolint docBlame]
noncomputable def coinWeights : Fin 2 → ℝ := fun _ => 1 / 2

-- The steps `1` and `-1`.
@[nolint docBlame]
noncomputable def coinSteps : Fin 2 → ℝ := ![1, -1]

/-- **From equal log-odds, with the steps $1$ and $-1$ equally likely, the log-odds after one step
have mean $0$ and second moment $1/4$, and after two steps the second moment is $1/4$ plus the mean
of $p_1 (1 - p_1)$.** -/
theorem coin_steps :
    meanAfter coinWeights coinSteps 1 (fun x => x) 0 = 0 ∧
    meanAfter coinWeights coinSteps 1 (fun x => x ^ 2) 0 = 1 / 4 ∧
    meanAfter coinWeights coinSteps 2 (fun x => x ^ 2) 0 =
      1 / 4 + meanAfter coinWeights coinSteps 1 (fun x => sigmoid x * (1 - sigmoid x)) 0 := by
  have hw : ∑ i, coinWeights i = 1 := by simp [coinWeights]
  have hv : ∑ i, coinWeights i * coinSteps i ^ 2 = 1 := by
    simp [coinWeights, coinSteps, Fin.sum_univ_two]; norm_num
  obtain ⟨h1, -⟩ := noise_account coinWeights coinSteps hw 1 0
  obtain ⟨-, h2⟩ := noise_account coinWeights coinSteps hw 1 0
  obtain ⟨-, h3⟩ := noise_account coinWeights coinSteps hw 2 0
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, hv]
    simp [meanAfter, sigmoid_zero]
    norm_num
  · rw [h3, hv, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [meanAfter, sigmoid_zero]
    norm_num

/-- **With a sure step $1$, from equal log-odds the log-odds after one step have second moment
$1/4$.** -/
theorem sure_step :
    meanAfter (fun _ : Unit => (1 : ℝ)) (fun _ => 1) 1 (fun x => x ^ 2) 0 = 1 / 4 := by
  obtain ⟨-, h⟩ := noise_account (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (by simp) 1 0
  rw [h]
  simp [meanAfter, sigmoid_zero]
  norm_num

/-- **When the reward is always equal to the baseline, so that every step is $0$, the log-odds never
move.** -/
theorem baseline_equal_to_sure_reward (T : ℕ) (f : ℝ → ℝ) (ℓ : ℝ) :
    meanAfter (fun _ : Unit => (1 : ℝ)) (fun _ => 0) T f ℓ = f ℓ :=
  (no_drift (fun _ : Unit => (1 : ℝ)) (fun _ => 0) (by simp) ℓ).2.2.2 (fun _ => zero_le_one)
    (by simp) T f

/-- **For logits $\theta_1 = \log 3$ and $\theta_0 = 0$, the first answer has probability $3/4$.**
-/
theorem logits_example :
    exp (log 3) / (exp (log 3) + exp 0) = sigmoid (log 3 - 0) ∧
    sigmoid (log 3 - 0) = 3 / 4 := by
  obtain ⟨-, -, h, -⟩ := no_drift (fun _ : Unit => (1 : ℝ)) (fun _ => 0) (by simp) 0
  have h1 := (h (fun b => if b then log 3 else 0) 1 1 0 true).1
  simp only [↓reduceIte, Bool.false_eq_true] at h1
  refine ⟨h1, ?_⟩
  rw [← h1, exp_log (by norm_num), exp_zero]
  norm_num

end CSLibExtTest.MachineLearning.ChoiceBetweenEqualAnswers
