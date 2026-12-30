/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximateIterationCounterexamples
import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the counterexamples of approximate dynamic programming

* Least-squares value iteration with equal weights: the factor is `6 γ / 5`, so for `γ ≥ 0` the
  iterates tend to `0` for every start exactly when `γ < 5/6`; with `γ = 9/10` they grow like
  `(27/25) ^ n` from `θ₀ = 1`, although the value of the chain is `0`, represented by `θ = 0`.
* Approximate policy iteration with `b = 1` and `γ = 3/4`: the policies alternate between moving
  and staying at the first state (`Fin` index `0`); the optimal value is `(4, 3)`, the policy that
  moves has value `0` and loses `4`, and the evaluations are within `δ = 5` of the true values, so
  the asymptotic bound `2 γ δ / (1 - γ) ^ 2 = 120` holds, far from the actual loss `4`.
-/

open Cslib.Algorithms.Lean.MarkovDecision Filter Topology

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateIterationCounterexamples

/-! ### Least-squares value iteration -/

/-- The chain of the first example. -/
noncomputable def chain : MDP (Fin 2) Unit ℝ := ⟨fun _ _ => 0, fun _ _ y => if y = 1 then 1 else 0⟩

/-- One step of least-squares value iteration with equal weights. -/
def IsFitEq (γ θ θ' : ℝ) : Prop := IsMinOn (fun ϑ => ∑ s, (![1, 1] : Fin 2 → ℝ) s *
  ((![1, 2] : Fin 2 → ℝ) s * ϑ - bellman chain γ (fun y => (![1, 2] : Fin 2 → ℝ) y * θ) s) ^ 2)
  Set.univ θ'

/-- With equal weights the step multiplies the parameter by `6 γ / 5`. -/
theorem isFitEq_iff (γ θ θ' : ℝ) : IsFitEq γ θ θ' ↔ θ' = 6 * γ / 5 * θ := by
  have h := (fittedValueIteration_divergence (w₁ := 1) (w₂ := 1) (by norm_num) (by norm_num)
    (by norm_num)).1 γ θ θ'
  simp only at h
  rw [show γ * (2 * 1 + 4 * 1) / (1 + 4 * 1) = 6 * γ / 5 by ring] at h
  exact h

/-- With equal weights and `γ ≥ 0`, the iterates tend to `0` from every start exactly when
`γ < 5/6`. -/
example (γ : ℝ) (hγ : 0 ≤ γ) :
    (∀ θ : ℕ → ℝ, (∀ n, IsFitEq γ (θ n) (θ (n + 1))) → Tendsto θ atTop (𝓝 0)) ↔ γ < 5 / 6 := by
  have h := (fittedValueIteration_divergence (w₁ := 1) (w₂ := 1) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 γ hγ
  simp only at h
  rw [show γ * (2 * 1 + 4 * 1) / (1 + 4 * 1) = 6 * γ / 5 by ring] at h
  refine h.trans ?_
  constructor <;> intro h' <;> linarith

/-- With `γ = 9/10`, the iterates from `θ₀ = 1` are `(27/25) ^ n`, which grow without bound. -/
example : (∀ n, IsFitEq (9 / 10) ((27 / 25 : ℝ) ^ n) ((27 / 25) ^ (n + 1))) ∧
    Tendsto (fun n => |(27 / 25 : ℝ) ^ n|) atTop atTop := by
  refine ⟨fun n => (isFitEq_iff _ _ _).2 (by rw [pow_succ]; ring), ?_⟩
  simp only [abs_pow, abs_of_pos (show (0 : ℝ) < 27 / 25 by norm_num)]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The value of the chain is `0`, represented exactly by `θ = 0`. -/
example (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hM : chain.Stochastic) :
    optimalValue chain γ hM hγ0 hγ1 = fun s => (![1, 2] : Fin 2 → ℝ) s * 0 := by
  refine (eq_optimalValue_of_bellman_eq hM hγ0 hγ1 (funext fun s => ?_)).symm
  simp [bellman, qValue, chain]

/-- The chain is stochastic. -/
theorem chain_stochastic : chain.Stochastic :=
  ⟨fun _ _ y => by simp only [chain]; split_ifs <;> norm_num, fun _ _ => by simp [chain]⟩

/-! ### Approximate policy iteration -/

/-- The process of the second example with `b = 1`: at state `0`, the action `true` stays and
earns `1`, the action `false` moves to state `1`; state `1` returns to state `0`. -/
noncomputable def proc : MDP (Fin 2) Bool ℝ := ⟨fun s a => if s = 0 ∧ a = true then 1 else 0,
  fun s a y => if s = 0 ∧ a = false then (if y = 1 then 1 else 0) else (if y = 0 then 1 else 0)⟩

theorem proc_stochastic : proc.Stochastic := by
  refine ⟨fun s a y => by simp only [proc]; split_ifs <;> norm_num, fun s a => ?_⟩
  fin_cases s <;> cases a <;> simp [proc]

/-- The policies of approximate policy iteration: move at even steps, stay at odd steps. -/
def pol (k : ℕ) (_ : Fin 2) : Bool := decide (k % 2 = 1)

/-- Their evaluations, `0` for moving and `b / (1 - γ) = 4` for staying, times the feature. -/
noncomputable def evalFn (k : ℕ) (s : Fin 2) : ℝ :=
  (![1, 2] : Fin 2 → ℝ) s * (if k % 2 = 1 then 4 else 0)

theorem optimalValue_proc :
    optimalValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num) = ![4, 3] := by
  have h := (approxPolicyIteration_oscillation (b := 1) (γ := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.1
  norm_num at h
  exact (eq_optimalValue_of_bellman_eq proc_stochastic _ _ h).symm

theorem policyValue_pol (k : ℕ) :
    policyValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num) (pol k) =
      if k % 2 = 1 then ![4, 3] else 0 := by
  by_cases hk : k % 2 = 1
  · have h := (approxPolicyIteration_oscillation (b := 1) (γ := 3 / 4) (by norm_num)
      (by norm_num) (by norm_num)).2.2.2.2.1 (pol k) (by simp [pol, hk])
    norm_num at h
    simp only [hk, ite_true]
    exact (eq_policyValue_of_policyBellman_eq proc_stochastic _ _ _ h).symm
  · have h := (approxPolicyIteration_oscillation (b := 1) (γ := 3 / 4) (by norm_num)
      (by norm_num) (by norm_num)).2.2.2.2.2 (pol k) (by simp [pol, hk])
    simp only [hk, ite_false]
    exact (eq_policyValue_of_policyBellman_eq proc_stochastic _ _ _ h).symm

/-- The evaluations are within `δ = 5` of the true values. -/
theorem evalFn_close (k : ℕ) (s : Fin 2) :
    |evalFn k s - policyValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num) (pol k) s|
      ≤ 5 := by
  rw [policyValue_pol]
  by_cases hk : k % 2 = 1 <;> fin_cases s <;> norm_num [evalFn, hk]

/-- Each policy is greedy for the evaluation of the previous one. -/
theorem pol_greedy (k : ℕ) :
    policyBellman proc (3 / 4) (pol (k + 1)) (evalFn k) = bellman proc (3 / 4) (evalFn k) := by
  funext s
  have hk : (k + 1) % 2 = 1 ↔ ¬ k % 2 = 1 := by omega
  by_cases h : k % 2 = 1 <;> fin_cases s <;>
    simp [policyBellman, bellman, qValue, proc, pol, evalFn, h, hk, Finset.sup'_insert]
  norm_num

/-- The policy that moves loses `4`, and the asymptotic bound is `2 γ δ / (1 - γ) ^ 2 = 120` with
`δ = 5`. -/
example :
    dist (optimalValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num))
      (policyValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num) (pol 0)) = 4 ∧
    limsup (fun k => dist (optimalValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num))
      (policyValue proc (3 / 4) proc_stochastic (by norm_num) (by norm_num) (pol k))) atTop ≤
      120 := by
  refine ⟨?_, ?_⟩
  · rw [optimalValue_proc, policyValue_pol]
    simp only [show (0 : ℕ) % 2 = 1 ↔ False by decide, ite_false]
    rw [dist_pi_eq_iff (by norm_num)]
    refine ⟨⟨0, by norm_num [Real.dist_eq]⟩, fun s => ?_⟩
    fin_cases s <;> norm_num [Real.dist_eq]
  · have h := limsup_dist_optimalValue_policyValue_le proc_stochastic (γ := 3 / 4) (by norm_num)
      (by norm_num) evalFn_close pol_greedy
    norm_num at h
    exact h

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateIterationCounterexamples
