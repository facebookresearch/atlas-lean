/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.LearningTimePlateau

/-!
# Tests for the learning time from verifiable rewards

* Two answers, uniform start and step $2 \log 3$: one step raises the success rate from $1/2$ to
  $3/4$.
* Two answers with the initial success rate $1/100$ and step $1$: the iterates exist, the success
  rate needs at least $49$ steps to reach $1/2$, and it exceeds $1/2$ within $501$ steps.
-/

open Finset Real Cslib.MachineLearning Cslib.MachineLearning.VerifiableRewards.LearningTimePlateau

namespace CSLibExtTest.MachineLearning.VerifiableRewards.LearningTimePlateau

/-- The iterates of exact gradient ascent on the success probability of the answer `0` among two
answers, with step `η`, from the logits `θ₀`. -/
noncomputable def iter (η : ℝ) (θ₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => θ₀
  | n + 1 => fun a =>
      iter η θ₀ n a + η * SoftmaxBandit.gradient 0 (fun b => if b = 0 then 1 else 0) (iter η θ₀ n) a

/-- The iterates satisfy the update rule. -/
theorem iter_succ (η : ℝ) (θ₀ : Fin 2 → ℝ) (n : ℕ) (a : Fin 2) :
    iter η θ₀ (n + 1) a =
      iter η θ₀ n a + η * SoftmaxBandit.gradient 0 (fun b => if b = 0 then 1 else 0)
        (iter η θ₀ n) a := rfl

/-- **One step with two answers.** From uniform logits, one step of size $2 \log 3$ moves the
logits to $(\frac12 \log 3, -\frac12 \log 3)$ and the success rate from $1/2$ to $3/4$. -/
theorem one_step : softmax (iter (2 * Real.log 3) (fun _ => 0) 1) 0 = 3 / 4 := by
  have h0 : softmax (fun _ : Fin 2 => (0 : ℝ)) 0 = 1 / 2 := by
    simp [softmax]
  have h1 : softmax (fun _ : Fin 2 => (0 : ℝ)) 1 = 1 / 2 := by
    simp [softmax]
  have hθ : iter (2 * Real.log 3) (fun _ => 0) 1 = ![Real.log 3 / 2, -(Real.log 3 / 2)] := by
    funext a
    rw [iter_succ]
    simp only [iter, SoftmaxBandit.gradient, SoftmaxBandit.objective,
      SoftmaxBandit.regularizedValue, Fin.sum_univ_two, h0, h1]
    fin_cases a <;> simp [h0, h1] <;> ring
  rw [hθ]
  simp only [softmax, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h3 : exp (Real.log 3 / 2) * exp (Real.log 3 / 2) = 3 := by
    rw [← exp_add, add_halves, exp_log (by norm_num)]
  have e : exp (-(Real.log 3 / 2)) = exp (Real.log 3 / 2) / 3 := by
    rw [exp_neg, eq_div_iff (by norm_num)]
    have := exp_pos (Real.log 3 / 2)
    field_simp
    linarith
  rw [e]
  have := exp_pos (Real.log 3 / 2)
  field_simp
  ring

/-- The logits `(0, log 99)`, with the success rate `1/100`. -/
noncomputable def start : Fin 2 → ℝ := ![0, Real.log 99]

/-- The starting success rate is $1/100$. -/
theorem start_rate : softmax start 0 = 1 / 100 := by
  simp only [softmax, start, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, exp_zero, exp_log (by norm_num : (0 : ℝ) < 99)]
  norm_num

/-- **A small initial success rate.** With two answers, the initial success rate $1/100$ and the
step $1$, the success rate needs at least $49$ steps to reach $1/2$, and it exceeds $1/2$ after
at most $501$ steps. -/
theorem plateau :
    (∀ n : ℕ, 1 / 2 ≤ softmax (iter 1 start n) 0 → 49 ≤ n) ∧
      ∃ n : ℕ, n ≤ 501 ∧ 1 / 2 < softmax (iter 1 start n) 0 := by
  obtain ⟨-, -, -, -, h5, n, hn, hp⟩ := learning_time (c := (0 : Fin 2)) one_pos
    (θ := iter 1 start) (fun n a => iter_succ 1 start n a)
  have h0 : softmax (iter 1 start 0) 0 = 1 / 100 := start_rate
  refine ⟨fun m hm => ?_, n, ?_, hp⟩
  · have := h5 m hm
    rw [h0] at this
    norm_num at this
    exact_mod_cast this
  · rw [h0] at hn
    norm_num at hn
    exact_mod_cast hn

end CSLibExtTest.MachineLearning.VerifiableRewards.LearningTimePlateau
