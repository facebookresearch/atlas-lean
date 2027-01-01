/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.TokenBudget
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for a budget of tokens

Two strategies: the first succeeds with probability `9/10` for `10` tokens, the second with
probability `1/10` for `1` token.

* Many problems: with `ρ = 1/10`, every policy has an expected number of successes at most
  `(b + 9) / 10`, and always calling the second strategy gives at least `b / 10`.
* One problem: with `λ = (log 10) / 10`, every policy fails with probability at least
  `exp (-λ (b + 9))`, and always calling the first strategy fails with probability at most
  `exp (-λ b)`.
* Exact values for small budgets.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.TokenBudgetTests

open Finset Real Cslib.MachineLearning.VerifiableRewards.TokenBudget

-- The two strategies.
private noncomputable def P : Fin 2 → Bool → ℝ :=
  ![fun o => if o then 9 / 10 else 1 / 10, fun o => if o then 1 / 10 else 9 / 10]
private def cost : Fin 2 → Bool → ℕ+ := ![fun _ => 10, fun _ => 1]
private noncomputable def rew : Fin 2 → Bool → ℝ := fun _ o => if o then 1 else 0
private def ok : Fin 2 → Bool → Bool := fun _ o => o

private lemma hP : ∀ a o, 0 ≤ P a o := by
  intro a o; fin_cases a <;> cases o <;> norm_num [P]
private lemma hP1 : ∀ a, ∑ o, P a o = 1 := by
  intro a; fin_cases a <;> norm_num [P, Fintype.sum_bool]
private lemma hC : ∀ a o, (cost a o : ℕ) ≤ 10 := by
  intro a o; fin_cases a <;> norm_num [cost]

-- Many problems.
example : (∀ π h (b : ℕ), value P cost rew π h b ≤ 1 / 10 * (b + 10 - 1)) ∧
    ∀ h (b : ℕ), 1 / 10 * b ≤ value P cost rew (fun _ => 1) h b := by
  have T := many_problems (P := P) (cost := cost) rew hP hP1 hC (ρ := 1 / 10) (by norm_num)
  refine ⟨T.1 fun a => ?_, T.2.1 1 (by norm_num [meanReward, meanCost, P, cost, rew])⟩
  fin_cases a <;> norm_num [meanReward, meanCost, P, cost, rew]

-- `10^(1/10) ≥ 10/9`, so the second strategy has a weight at least `1` at `λ = (log 10) / 10`.
private lemma exp_ge : 10 / 9 ≤ exp (log 10 / 10) := by
  have h1 : exp (log 10 / 10) ^ 10 = 10 := by
    rw [← exp_nat_mul, show ((10 : ℕ) : ℝ) * (log 10 / 10) = log 10 by push_cast; ring,
      exp_log (by norm_num)]
  have h2 : (10 / 9 : ℝ) ^ 10 ≤ exp (log 10 / 10) ^ 10 := by rw [h1]; norm_num
  exact (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (by norm_num)).1 h2

-- One problem.
example : (∀ π h (b : ℕ), exp (-(log 10 / 10 * (b + 10 - 1))) ≤ failProb P cost ok π h b) ∧
    ∀ h (b : ℕ), failProb P cost ok (fun _ => 0) h b ≤ exp (-(log 10 / 10 * b)) := by
  have T := one_problem (P := P) (cost := cost) ok hP hP1 hC (l := log 10 / 10)
    (div_nonneg (log_nonneg (by norm_num)) (by norm_num))
  have hw0 : failWeight P cost ok 0 (log 10 / 10) = 1 :=
    cheap_or_expensive.2.2.1
  refine ⟨T.1 fun a => ?_, T.2.1 0 hw0.le⟩
  fin_cases a
  · exact hw0.ge
  · simp only [failWeight, Fintype.sum_bool, P, cost, ok]
    norm_num
    linarith [exp_ge]

-- Exact values for small budgets, always calling the second strategy.
example : failProb P cost ok (fun _ => 1) [] 1 = 9 / 10 ∧
    failProb P cost ok (fun _ => 1) [] 2 = 81 / 100 ∧
    value P cost rew (fun _ => 1) [] 1 = 1 / 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [failProb]
    norm_num [Fintype.sum_bool, P, cost, ok, failProb]
  · rw [failProb]
    norm_num [Fintype.sum_bool, P, cost, ok]
    rw [failProb]
    norm_num [Fintype.sum_bool, P, cost, ok, failProb]
  · rw [value]
    norm_num [Fintype.sum_bool, P, cost, rew, value]

end Cslib.MachineLearning.VerifiableRewards.TokenBudgetTests
