/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PeriodicPolicyIteration

/-!
# Tests for approximate policy iteration with periodic policies

* With period `1` the periodic policies are the stationary rules, and the finite-time bound gives
  the error bound for approximate policy iteration of `ApproximatePolicyIteration.lean`.
* One state, one action with reward `1` and `γ = 1/2`, estimates `5/2` of the value `2`
  (`ε = 1/2`), exact greedy steps and period `2`: after three steps the bound evaluates to `1`.
* With `γ = 1/2`, `ε = 1` and exact greedy steps, the asymptotic bound is `8/3` for period `2`
  and `4` for period `1`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PeriodicPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision

section Stationary

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- Period `1`: the error bound for approximate policy iteration.
example {μ : ℕ → S → A} {J : ℕ → S → ℝ} {δ : ℝ}
    (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (k : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        2 * γ * δ / (1 - γ) ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hJ 0 s)
  have h := dist_optimalValue_markovValue_periodicPolicyIteration_le hM hγ0 hγ1 (π := μ)
    (J := J) (ε := δ) (ε' := 0) (m := 1) (n := k) one_pos (by omega)
    (fun j _ _ => by
      simp only [Nat.mod_one, Nat.sub_zero]
      rw [markovValue_const hM hγ0 hγ1]
      exact (dist_pi_le_iff hδ).2 fun s => by rw [Real.dist_eq]; exact hJ j s)
    (fun j _ _ => by rw [hμ, dist_self])
  simp only [Nat.mod_one, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, pow_one,
    add_zero] at h
  rw [markovValue_const hM hγ0 hγ1, markovValue_const hM hγ0 hγ1] at h
  have h1 : optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)) := by
    have := dist_le_pi_dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)) s
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have h2 : (1 - γ ^ k) * (2 * γ * δ / ((1 - γ) * (1 - γ))) ≤ 2 * γ * δ / (1 - γ) ^ 2 := by
    rw [← pow_two]
    have : 0 ≤ 2 * γ * δ / (1 - γ) ^ 2 := by positivity
    nlinarith [pow_nonneg hγ0 k]
  linarith

end Stationary

section OneState

/-- One state and one action, with reward `1`. -/
def unitMDP : MDP Unit Unit ℝ := ⟨fun _ _ => 1, fun _ _ _ => 1⟩

theorem unitMDP_stochastic : unitMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [unitMDP]⟩

theorem policyBellman_unitMDP (μ : Unit → Unit) (V : Unit → ℝ) :
    policyBellman unitMDP (1 / 2) μ V = fun _ => 1 + 1 / 2 * V () := by
  funext s
  simp [policyBellman, qValue, unitMDP]

theorem bellman_unitMDP (V : Unit → ℝ) :
    bellman unitMDP (1 / 2) V = fun _ => 1 + 1 / 2 * V () := by
  funext s
  simp [bellman, qValue, unitMDP]

theorem policyValue_unitMDP (μ : Unit → Unit) :
    policyValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num) μ =
      fun _ => 2 :=
  (eq_policyValue_of_policyBellman_eq unitMDP_stochastic (by norm_num) (by norm_num) μ
    (by rw [policyBellman_unitMDP]; norm_num)).symm

theorem optimalValue_unitMDP :
    optimalValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num) = fun _ => 2 :=
  (eq_optimalValue_of_bellman_eq unitMDP_stochastic (by norm_num) (by norm_num)
    (by rw [bellman_unitMDP]; norm_num)).symm

theorem markovValue_unitMDP (σ : ℕ → Unit → Unit) :
    markovValue unitMDP (1 / 2) σ = fun _ => 2 := by
  have hσ : σ = fun _ _ => () := funext fun _ => funext fun _ => rfl
  rw [hσ, markovValue_const unitMDP_stochastic (by norm_num) (by norm_num),
    policyValue_unitMDP]

-- Estimates `5/2` of the value `2`, exact greedy steps, period `2`, three steps: the bound is `1`.
example : dist (optimalValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num))
    (markovValue unitMDP (1 / 2) fun t => (fun _ _ => () : ℕ → Unit → Unit) (3 - t % 2)) ≤
      1 := by
  have h := dist_optimalValue_markovValue_periodicPolicyIteration_le (M := unitMDP)
    (γ := 1 / 2) unitMDP_stochastic (by norm_num) (by norm_num) (π := fun _ _ => ())
    (J := fun _ _ => 5 / 2) (ε := 1 / 2) (ε' := 0) (m := 2) (n := 3) (by norm_num) (by norm_num)
    (fun k _ _ => by
      rw [markovValue_unitMDP, dist_pi_const, Real.dist_eq]
      norm_num)
    (fun k _ _ => by rw [policyBellman_unitMDP, bellman_unitMDP, dist_self])
  refine h.trans (le_of_eq ?_)
  rw [optimalValue_unitMDP, markovValue_unitMDP, dist_self]
  norm_num

-- The asymptotic bounds for `γ = 1/2`, `ε = 1` and exact greedy steps: `8/3` for period `2`,
-- `4` for period `1`.
example : (2 * (1 / 2) * 1 + 0) / ((1 - 1 / 2) * (1 - (1 / 2) ^ 2)) = (8 / 3 : ℝ) ∧
    (2 * (1 / 2) * 1 + 0) / ((1 - 1 / 2) * (1 - (1 / 2) ^ 1)) = (4 : ℝ) := by
  norm_num

end OneState

end CSLibExtTest.Algorithms.Lean.MDP.PeriodicPolicyIteration
