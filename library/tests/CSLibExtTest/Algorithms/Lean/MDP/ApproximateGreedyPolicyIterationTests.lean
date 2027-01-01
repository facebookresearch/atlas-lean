/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximateGreedyPolicyIteration

/-!
# Tests for approximate policy iteration with approximate greedy steps

* With exact greedy steps (`ε = 0`) the bound is that of exact-greedy approximate policy
  iteration, `γ ^ k ‖V* - V^{μ₀}‖∞ + 2 γ δ / (1 - γ) ^ 2`.
* The bound is attained: with one state, two actions of rewards `1` and `1/2`, discount `0` and
  exact evaluation, always choosing the second action is greedy within `ε = 1/2`, and after one
  step the loss is exactly the bound `1/2`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateGreedyPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision

-- Exact greedy steps: the bound with `ε = 0`.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : ℕ → S → A} {J : ℕ → S → ℝ} {δ : ℝ}
    (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (k : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        2 * γ * δ / (1 - γ) ^ 2 := by
  have h := (approxGreedyPI_le hM hγ0 hγ1 (ε := 0) hJ
    (fun k s => by rw [congrFun (hμ k) s, sub_zero]) k s).2
  rwa [zero_add] at h

/-- One state, two actions: reward `1` for `true` and `1/2` for `false`, and a self-loop. -/
noncomputable def twoReward : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 1 / 2
  prob _ _ _ := 1

theorem twoReward_stochastic : twoReward.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoReward]⟩

theorem bellman_twoReward (V : Unit → ℝ) (s : Unit) : bellman twoReward 0 V s = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · cases a <;> norm_num [qValue, twoReward]
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
    norm_num [qValue, twoReward]

theorem optimalValue_twoReward :
    optimalValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one = fun _ => 1 :=
  (eq_optimalValue_of_bellman_eq twoReward_stochastic le_rfl zero_lt_one
    (funext fun s => bellman_twoReward _ s)).symm

theorem policyValue_twoReward_false :
    policyValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one (fun _ => false) =
      fun _ => 1 / 2 := by
  refine (eq_policyValue_of_policyBellman_eq twoReward_stochastic le_rfl zero_lt_one _ ?_).symm
  funext s
  norm_num [policyBellman, qValue, twoReward]

-- Always choosing `false`, with exact evaluation: greedy within `1/2`, and the loss after one
-- step is exactly the bound `1/2`.
example :
    optimalValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one () -
        policyValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one (fun _ => false) () =
      1 / 2 ∧
    optimalValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one () -
        policyValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one (fun _ => false) () ≤
      1 / 2 := by
  refine ⟨by rw [optimalValue_twoReward, policyValue_twoReward_false]; norm_num, ?_⟩
  have hJ : ∀ (k : ℕ) (s : Unit), |(fun _ _ => (1 / 2 : ℝ)) k s -
      policyValue twoReward 0 twoReward_stochastic le_rfl zero_lt_one
        ((fun _ _ => false) k) s| ≤ 0 := fun k s => by
    rw [policyValue_twoReward_false]; norm_num
  have hμ : ∀ (k : ℕ) (s : Unit), bellman twoReward 0 ((fun _ _ => (1 / 2 : ℝ)) k) s - 1 / 2 ≤
      policyBellman twoReward 0 ((fun _ _ => false) (k + 1)) ((fun _ _ => (1 / 2 : ℝ)) k) s :=
    fun k s => by
      rw [bellman_twoReward]
      norm_num [policyBellman, qValue, twoReward]
  have h := (approxGreedyPI_le twoReward_stochastic le_rfl zero_lt_one hJ hμ 1 ()).2
  norm_num at h
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateGreedyPolicyIteration
