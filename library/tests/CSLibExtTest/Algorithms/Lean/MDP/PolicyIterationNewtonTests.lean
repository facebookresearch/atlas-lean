/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PolicyIterationNewton
import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound

/-!
# Tests for policy iteration as Newton's method

* The Newton step: for `π` greedy for `W`, `V^π = W + (I - γ P^π)⁻¹ (T W - W)`, from
  `policyValue_sub_eq_mrpValue_residual`.
* `dist_optimalValue_policyValue_le_of_greedy` (`‖V* - V^π‖∞ ≤ 2 γ / (1 - γ) ‖V* - W‖∞`) is the
  case `κ = 1`, `c = 0` of the total-variation bound.
* When the transitions do not depend on the action, one step from any `W` is exact.
* Three states and `γ = 1/2` where every positive gap is `1` and one step of policy iteration from
  an error `2` leaves an error `1 = (γ² / Δ) · 2²`: the constant `γ² / Δ` is attained.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace CSLibExtTest.Algorithms.Lean.MDP.PolicyIterationNewton

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

/-! ### The Newton step -/

/-- For `π` greedy for `W`, `V^π = W + (I - γ P^π)⁻¹ (T W - W)`. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (W : S → ℝ) (π : S → A)
    (hgreedy : policyBellman M γ π W = bellman M γ W) :
    policyValue M γ hM hγ0 hγ1 π = W + mrpValue (transitionMatrix M π)
      (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 (bellman M γ W - W) := by
  rw [← hgreedy, ← policyValue_sub_eq_mrpValue_residual, add_sub_cancel]

/-! ### The bound for greedy policies as the case `κ = 1`, `c = 0` -/

/-- `‖V* - V^π‖∞ ≤ 2 γ / (1 - γ) ‖V* - W‖∞` for `π` greedy for `W`. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (W : S → ℝ) (π : S → A)
    (hgreedy : policyBellman M γ π W = bellman M γ W) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
      2 * γ / (1 - γ) * dist (optimalValue M γ hM hγ0 hγ1) W := by
  set πstar := greedy M γ (optimalValue M γ hM hγ0 hγ1)
  obtain ⟨-, h⟩ := policyIteration_newton_step hM hγ0 hγ1 W π hgreedy
  obtain ⟨-, -, -, h4, -⟩ := h πstar (policyValue_greedy hM hγ0 hγ1)
  have htv : ∀ s, (∑ y, |M.prob s (πstar s) y - M.prob s (π s) y|) / 2 ≤ 1 := fun s ↦ by
    have : ∑ y, |M.prob s (πstar s) y - M.prob s (π s) y| ≤
        ∑ y, (M.prob s (πstar s) y + M.prob s (π s) y) :=
      sum_le_sum fun y _ ↦ (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hM.1 _ _ _), abs_of_nonneg (hM.1 _ _ _)])
    rw [sum_add_distrib, hM.2, hM.2] at this
    linarith
  have hd : dist (fun s ↦ optimalValue M γ hM hγ0 hγ1 s - W s) (fun _ ↦ (0 : ℝ)) =
      dist (optimalValue M γ hM hγ0 hγ1) W := by
    apply le_antisymm
    · refine (dist_pi_le_iff dist_nonneg).2 fun s ↦ ?_
      rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
      exact dist_le_pi_dist _ W s
    · refine (dist_pi_le_iff dist_nonneg).2 fun s ↦ ?_
      have h := dist_le_pi_dist (fun s ↦ optimalValue M γ hM hγ0 hγ1 s - W s)
        (fun _ ↦ (0 : ℝ)) s
      rw [Real.dist_eq, sub_zero] at h
      rw [Real.dist_eq]
      exact h
  have := h4 1 0 htv
  rwa [hd, mul_one] at this

/-! ### Transitions that do not depend on the action -/

/-- If the transitions do not depend on the action, a policy greedy for any `W` is optimal. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP : ∀ s a b y, M.prob s a y = M.prob s b y) (W : S → ℝ) (π : S → A)
    (hgreedy : policyBellman M γ π W = bellman M γ W) :
    policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := by
  set πstar := greedy M γ (optimalValue M γ hM hγ0 hγ1)
  obtain ⟨-, h⟩ := policyIteration_newton_step hM hγ0 hγ1 W π hgreedy
  obtain ⟨-, -, -, h4, -⟩ := h πstar (policyValue_greedy hM hγ0 hγ1)
  have := h4 0 0 fun s ↦ by simp [hP s (πstar s) (π s)]
  rw [mul_zero, zero_div, zero_mul] at this
  exact (dist_le_zero.1 this).symm

/-! ### Three states: the constant `γ² / Δ` is attained -/

/-- States `0`, `1`, `2` and actions `false`, `true`. From `0`, `false` leads to `1` and `true` to
`2`; `1` and `2` are absorbing. The only nonzero reward is `1`, for `false` in state `1`. -/
def M₃ : MDP (Fin 3) Bool ℝ :=
  ⟨fun s a ↦ if s = 1 ∧ a = false then 1 else 0,
    fun s a y ↦ if s = 0 then (if y = (if a then 2 else 1) then 1 else 0)
      else if y = s then 1 else 0⟩

theorem M₃_stochastic : M₃.Stochastic := by
  refine ⟨fun s a y ↦ by simp only [M₃]; split_ifs <;> norm_num, fun s a ↦ ?_⟩
  fin_cases s <;> cases a <;> simp [M₃]

theorem bellman_M₃ (V : Fin 3 → ℝ) (s : Fin 3) :
    bellman M₃ (1 / 2) V s = max (qValue M₃ (1 / 2) V s false) (qValue M₃ (1 / 2) V s true) :=
  le_antisymm (sup'_le _ _ fun a _ ↦ by cases a <;> simp)
    (max_le (le_sup' (qValue M₃ (1 / 2) V s) (mem_univ false))
      (le_sup' (qValue M₃ (1 / 2) V s) (mem_univ true)))

theorem optimalValue_M₃ :
    optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) = ![1, 2, 0] := by
  refine (eq_optimalValue_of_bellman_eq M₃_stochastic (by norm_num) (by norm_num) ?_).symm
  funext s
  rw [bellman_M₃]
  fin_cases s <;> norm_num [qValue, M₃, Fin.sum_univ_three]

theorem policyValue_M₃_true :
    policyValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) (fun _ ↦ true) = 0 := by
  refine (eq_policyValue_of_policyBellman_eq M₃_stochastic (by norm_num) (by norm_num) _ ?_).symm
  funext s
  fin_cases s <;> norm_num [policyBellman, qValue, M₃, Fin.sum_univ_three]

theorem policyValue_M₃_improved :
    policyValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) ![true, false, true] =
      ![0, 2, 0] := by
  refine (eq_policyValue_of_policyBellman_eq M₃_stochastic (by norm_num) (by norm_num) _ ?_).symm
  funext s
  fin_cases s <;> norm_num [policyBellman, qValue, M₃, Fin.sum_univ_three]

/-- Every positive gap is `1`; the policy `(true, false, true)` is greedy for the value `0` of the
policy `true` (with a tie in state `0`); the errors are `2` before and `1` after the step, and
`1 = ((1/2)² / 1) · 2²`, so the bound of the quadratic theorem holds with equality. -/
example :
    (∀ s a, 0 < optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) s -
        qValue M₃ (1 / 2) (optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num)) s a →
      1 ≤ optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) s -
        qValue M₃ (1 / 2) (optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num)) s a) ∧
    policyBellman M₃ (1 / 2) ![true, false, true]
        (policyValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) (fun _ ↦ true)) =
      bellman M₃ (1 / 2)
        (policyValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) (fun _ ↦ true)) ∧
    dist (optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num))
        (policyValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) (fun _ ↦ true)) = 2 ∧
    dist (optimalValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num))
        (policyValue M₃ (1 / 2) M₃_stochastic (by norm_num) (by norm_num) ![true, false, true]) =
      (1 / 2) ^ 2 / 1 * 2 ^ 2 := by
  rw [optimalValue_M₃, policyValue_M₃_true, policyValue_M₃_improved]
  refine ⟨fun s a ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases s <;> cases a <;> norm_num [qValue, M₃, Fin.sum_univ_three]
  · funext s
    rw [bellman_M₃]
    fin_cases s <;> norm_num [policyBellman, qValue, M₃, Fin.sum_univ_three]
  · apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun s ↦ ?_
      fin_cases s <;> norm_num [Real.dist_eq]
    · calc (2 : ℝ) = dist ((![1, 2, 0] : Fin 3 → ℝ) 1) ((0 : Fin 3 → ℝ) 1) := by
            norm_num [Real.dist_eq]
        _ ≤ _ := dist_le_pi_dist _ _ 1
  · apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun s ↦ ?_
      fin_cases s <;> norm_num [Real.dist_eq]
    · calc (1 / 2 : ℝ) ^ 2 / 1 * 2 ^ 2
            = dist ((![1, 2, 0] : Fin 3 → ℝ) 0) ((![0, 2, 0] : Fin 3 → ℝ) 0) := by
            norm_num [Real.dist_eq]
        _ ≤ _ := dist_le_pi_dist _ _ 0

end CSLibExtTest.Algorithms.Lean.MDP.PolicyIterationNewton
