/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ImportanceEstimateConfidence
import CSLibExt.MachineLearning.Bandit.Exp3

/-!
# Tests for the upper confidence bounds of importance-weighted estimates

* For Exp3 with $\gamma \in (0, 1]$, whose probabilities are at least $\gamma / k$, and $s = 1$:
  the probability that some arm has $\sum_t (x_t(j) - \hat x_t(j) - 1/p_t(j)) \ge c$ is at most
  $k e^{-c}$.
* The exponential moment is at most $1$ for every policy with positive probabilities, for
  $s = 1/2$.

The examples assume rewards in $[0, 1]$, and the second a policy with positive probabilities.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ImportanceEstimateConfidence

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- For Exp3 and $s = 1$, the tail is at most $k e^{-c}$. -/
example {k n : ℕ} [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (x : Fin n → Fin k → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    (actionLaw (exp3 γ) x).toOuterMeasure {a | ∃ j, c ≤ ∑ t : Fin n,
        (x t j - importanceEstimate j (x t)
            (fun i ↦ (exp3 γ t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t) -
          1 / (exp3 γ t (Fin.take t t.isLt.le (history x a)) j).toReal)} ≤
      ENNReal.ofReal (k * Real.exp (-c)) := by
  have hπ : ∀ (t : ℕ) (h : Fin t → Fin k × ℝ) (i : Fin k), 0 < (exp3 γ t h i).toReal :=
    fun t h i ↦ by
      rw [exp3_apply_toReal]
      exact exp3Prob_pos γ.2.1 γ.2.2 _ i
  simpa using toOuterMeasure_exists_le_sum_sub_importanceEstimate (exp3 γ) hπ one_pos le_rfl x
    hx c

/-- The exponential moment for $s = 1/2$. -/
example {k n : ℕ} (π : Policy k) (hπ : ∀ t h i, 0 < (π t h i).toReal) (j : Fin k)
    (x : Fin n → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    (actionLaw π x).expect (fun a ↦ Real.exp (∑ t : Fin n,
      (1 / 2 * (x t j - importanceEstimate j (x t)
          (fun i ↦ (π t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t)) -
        (1 / 2) ^ 2 / (π t (Fin.take t t.isLt.le (history x a)) j).toReal))) ≤ 1 :=
  expect_exp_sum_sub_importanceEstimate_le_one π hπ j (by norm_num) (by norm_num) x hx

end CSLibExtTest.MachineLearning.Bandit.ImportanceEstimateConfidence
