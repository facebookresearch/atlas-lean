/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BellmanErrorUnidentifiable
import Mathlib.Tactic.NormNum

/-!
# Tests for the Bellman error that cannot be learned from data

* Discount $1/2$: the Bellman error of process 2 has the unique minimizer $(-2/9, 2/9)$ with
  minimum $4/9$, while the temporal-difference fixed point $0$ has a larger Bellman error in
  process 2.
* Discount $9/10$: the unique minimizer is $(-90/281, 90/281)$ with minimum $100/281$.
* Start at $a$: the two processes started from the state $a$ give the same probability to every
  sequence of labels and rewards.
-/

open Cslib.Algorithms.Lean.MarkovDecision.BellmanErrorUnidentifiable

namespace CSLibExtTest.Algorithms.Lean.MDP.BellmanErrorUnidentifiable

/-- **Discount $1/2$.** For $\gamma = 1/2$ the Bellman error of process 2 under its stationary law
is at least $4/9$, with equality only at $(-2/9, 2/9)$; the weights $0$, where the mean
temporal-difference update vanishes, have a Bellman error larger than $4/9$ in process 2. -/
theorem half_discount :
    (∀ w : Fin 2 → ℝ, 4 / 9 ≤ bellmanError d₂ K₂ label₂ (1 / 2) w ∧
      (bellmanError d₂ K₂ label₂ (1 / 2) w = 4 / 9 ↔ w = ![-(2 / 9), 2 / 9])) ∧
    (∀ l, tdUpdate d₂ K₂ label₂ (1 / 2) 0 l = 0) ∧
    4 / 9 < bellmanError d₂ K₂ label₂ (1 / 2) 0 := by
  obtain ⟨-, -, -, -, -, h4, h6, h5, -⟩ :=
    bellman_error_not_identifiable (γ := 1 / 2) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) / ((1 / 2) ^ 2 + 2) = 4 / 9 := by norm_num
  have e2 : ((1 : ℝ) / 2) / ((1 / 2) ^ 2 + 2) = 2 / 9 := by norm_num
  rw [e1, e2] at h4
  have htd : ∀ l, tdUpdate d₂ K₂ label₂ (1 / 2) 0 l = 0 := fun l => by
    rw [← h6]
    exact (h5 0).2 rfl l
  refine ⟨h4, htd, lt_of_le_of_ne (h4 0).1 fun h => ?_⟩
  have h0 := congrFun ((h4 0).2.1 h.symm) 1
  norm_num at h0

/-- **Discount $9/10$.** For $\gamma = 9/10$ the Bellman error of process 2 under its stationary
law is at least $100/281$, with equality only at $(-90/281, 90/281)$. -/
theorem nine_tenths_discount (w : Fin 2 → ℝ) :
    100 / 281 ≤ bellmanError d₂ K₂ label₂ (9 / 10) w ∧
      (bellmanError d₂ K₂ label₂ (9 / 10) w = 100 / 281 ↔ w = ![-(90 / 281), 90 / 281]) := by
  obtain ⟨-, -, -, -, -, h4, -⟩ :=
    bellman_error_not_identifiable (γ := 9 / 10) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) / ((9 / 10) ^ 2 + 2) = 100 / 281 := by norm_num
  have e2 : ((9 : ℝ) / 10) / ((9 / 10) ^ 2 + 2) = 90 / 281 := by norm_num
  rw [e1, e2] at h4
  exact h4 w

/-- **Start at $a$.** Started from the state $a$, the two processes give the same probability to
every sequence of labels and rewards. -/
theorem start_at_a (n : ℕ) (x : Fin (n + 1) → Fin 2) (r : Fin n → ℝ) :
    dataProb ![1, 0] K₁ id n x r = dataProb ![1, 0, 0] K₂ label₂ n x r :=
  (bellman_error_not_identifiable (γ := 1 / 2) (by norm_num) (by norm_num)).1 _ _
    (by simp) (by simp) (by simp) n x r

end CSLibExtTest.Algorithms.Lean.MDP.BellmanErrorUnidentifiable
