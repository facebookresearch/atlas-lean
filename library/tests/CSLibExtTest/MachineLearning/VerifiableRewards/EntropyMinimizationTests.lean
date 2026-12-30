/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SoftmaxBanditGradients
import CSLibExt.MachineLearning.VerifiableRewards.EntropyMinimization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for minimizing the entropy of a softmax policy

All runs are defined by recursion, as gradient descent on the entropy from given logits.

* The entropy of $\pi = \mathrm{softmax}(\theta)$ has the partial derivatives
  $-\pi(a)(\log \pi(a) + H(\pi))$ in the logits: the gradient of the entropy-regularized objective
  of a softmax bandit with zero rewards and temperature $1$. So the runs of the theorems are runs
  of gradient descent on the entropy.
* The uniform policy on two answers is a critical point of the entropy: these partial derivatives
  vanish at the logits $0$.
* The answers "7", "seven" and "8" with the start logits $(\log 3, \log 3, \log 4)$ and the step
  $1/10$: the wrong answer "8" stays the most likely, its probability never decreases, and the
  probability of a right answer is $3/5$ at the start, never increases and tends to $0$.
* Two answers with the start logits $(1, 0)$ and the step $1$: the gap of the logits stays at least
  $1$, so the first answer stays ahead.

Every hypothesis of the theorems is proved for these runs.
-/

namespace Cslib.MachineLearning.VerifiableRewards.EntropyMinimization

open Real Filter Topology

-- Gradient descent on the entropy with the step `η`, from the logits `θ₀`.
private noncomputable def run {n : ℕ} (η : ℝ) (θ₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => θ₀
  | t + 1 => fun a => run η θ₀ t a + η * (softmax (run η θ₀ t) a *
      (log (softmax (run η θ₀ t) a) + ∑ y, negMulLog (softmax (run η θ₀ t) y)))

-- The partial derivatives of the entropy in the logits, from the softmax bandit with zero rewards.
example {Y : Type*} [Fintype Y] [Nonempty Y] (θ : Y → ℝ) :
    HasFDerivAt (fun w => ∑ y, negMulLog (softmax w y))
      (dotL fun a => -(softmax θ a * (log (softmax θ a) + ∑ y, negMulLog (softmax θ y)))) θ := by
  have h := SoftmaxBandit.hasFDerivAt_objective (ι := Y) 1 (fun _ => 0) θ
  convert h using 1
  · funext w
    simp [SoftmaxBandit.objective, SoftmaxBandit.regularizedValue, negMulLog,
      Finset.sum_neg_distrib]
  · congr 1
    funext a
    simp [SoftmaxBandit.gradient, SoftmaxBandit.objective, SoftmaxBandit.regularizedValue,
      negMulLog, Finset.sum_neg_distrib]
    ring

-- The uniform policy on two answers is a critical point of the entropy.
example : (fun a : Fin 2 => -(softmax (0 : Fin 2 → ℝ) a *
    (log (softmax (0 : Fin 2 → ℝ) a) + ∑ y, negMulLog (softmax (0 : Fin 2 → ℝ) y)))) = 0 := by
  have h : ∀ a : Fin 2, softmax (0 : Fin 2 → ℝ) a = 1 / 2 := by
    intro a
    simp only [softmax, Pi.zero_apply, exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  funext a
  simp only [h, Fin.sum_univ_two, negMulLog, Pi.zero_apply, one_div, log_inv]
  ring

-- The right answer written in two ways loses to the wrong answer.
example : softmax (run (1 / 10) ![log 3, log 3, log 4] 0) 0 +
      softmax (run (1 / 10) ![log 3, log 3, log 4] 0) 1 = 3 / 5 ∧
    Antitone (fun t => softmax (run (1 / 10) ![log 3, log 3, log 4] t) 0 +
      softmax (run (1 / 10) ![log 3, log 3, log 4] t) 1) ∧
    Tendsto (fun t => softmax (run (1 / 10) ![log 3, log 3, log 4] t) 0 +
      softmax (run (1 / 10) ![log 3, log 3, log 4] t) 1) atTop (𝓝 0) :=
  right_answer_written_two_ways (by norm_num) _ rfl fun _ _ => rfl

-- The wrong answer stays the most likely and its probability never decreases.
example : (∀ t b, softmax (run (1 / 10) ![log 3, log 3, log 4] t) b ≤
      softmax (run (1 / 10) ![log 3, log 3, log 4] t) 2) ∧
    Monotone fun t => softmax (run (1 / 10) ![log 3, log 3, log 4] t) 2 := by
  have hl : log 3 ≤ log 4 := log_le_log (by norm_num) (by norm_num)
  obtain ⟨-, h2, h3⟩ := most_likely_answer_locks_in (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (run (1 / 10) ![log 3, log 3, log 4]) (fun _ _ => rfl) (a := 2) fun b => by
      fin_cases b <;> simp [run, hl]
  exact ⟨h2, h3⟩

-- With two answers, the answer ahead at the start stays ahead.
example (t : ℕ) : 1 ≤ run 1 ![1, 0] t 0 - run 1 ![1, 0] t 1 := by
  obtain ⟨h, -, -⟩ := most_likely_answer_locks_in zero_le_one (run 1 ![1, 0]) (fun _ _ => rfl)
    (a := 0) fun b => by fin_cases b <;> simp [run]
  induction t with
  | zero => simp [run]
  | succ t ih => exact ih.trans (h t 1)

end Cslib.MachineLearning.VerifiableRewards.EntropyMinimization
