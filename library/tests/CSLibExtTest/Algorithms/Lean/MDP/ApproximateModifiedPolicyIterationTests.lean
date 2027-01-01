/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ApproximateModifiedPolicyIteration
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for approximate modified policy iteration

* Modified policy iteration, with `m k ≥ 1` evaluation steps at step `k`, is the case of a single
  iterate.
* The bound for approximate value iteration,
  `limsup_dist_optimalValue_policyValue_approximateValueIteration_le`, is the case of one
  evaluation step and exactly greedy policies.
* A concrete run: one state, the action `true` pays `1` and `false` pays `0`, `γ = 1/2`. With
  `ε' = 1` the policy that always plays `false` may be taken at every step, from `V 0 = 0`, with
  `V k = 0` and `ε = 0`. Its loss is `V* - V^{false} = 2 - 0 = 2`, and the bound is `4` at every
  step.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateModifiedPolicyIteration

open Filter Topology Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- Modified policy iteration with `m k ≥ 1` evaluation steps at step `k`. -/
example [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : ℕ → S → ℝ}
    {π : ℕ → S → A} {m : ℕ → ℕ} {ε ε' : ℝ} (hm : ∀ k, 1 ≤ m k)
    (hπ : ∀ k s, bellman M γ (V k) s - ε' ≤ policyBellman M γ (π (k + 1)) (V k) s)
    (hV : ∀ k s, |V (k + 1) s - (policyBellman M γ (π (k + 1)))^[m k] (V k) s| ≤ ε)
    (k : ℕ) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π (k + 1))) ≤
      (2 * γ ^ (k + 1) * dist (V 0) (bellman M γ (V 0)) + γ ^ k * ε') / (1 - γ) +
        (1 - γ ^ k) * ((2 * γ * ε + ε') / (1 - γ) ^ 2) :=
  (dist_optimalValue_policyValue_ampi_le hM hγ0 hγ1 (t := fun k => {m k}) (w := fun _ _ => 1)
    (fun k m' hm' => by rw [Finset.mem_singleton.1 hm']; exact hm k)
    (fun _ _ _ => zero_le_one) (fun _ => by simp) hπ (fun k s => by simpa using hV k s)).1 k

/-- The bound for approximate value iteration, from one evaluation step and exactly greedy
policies. -/
example [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : ℕ → S → ℝ}
    {π : ℕ → S → A} {ε : ℝ} (hstep : ∀ n, dist (bellman M γ (V n)) (V (n + 1)) ≤ ε)
    (hgreedy : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) :
    limsup (fun n => dist (optimalValue M γ hM hγ0 hγ1)
      (policyValue M γ hM hγ0 hγ1 (π n))) atTop ≤ 2 * γ * ε / (1 - γ) ^ 2 := by
  have h := (dist_optimalValue_policyValue_ampi_le hM hγ0 hγ1 (V := V) (π := fun k => π (k - 1))
    (t := fun _ => {1}) (w := fun _ _ => 1) (ε := ε) (ε' := 0)
    (fun _ m hm => by rw [Finset.mem_singleton.1 hm]) (fun _ _ _ => zero_le_one)
    (fun _ => by simp) (fun k s => by simp [hgreedy k]) (fun k s => by
      simp only [Finset.sum_singleton, one_mul, Function.iterate_one, Nat.add_sub_cancel,
        hgreedy k]
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ s).trans (hstep k))).2
  simpa using h

/-- One state; the action `true` pays `1`, the action `false` pays `0`. -/
noncomputable def coin : MDP Unit Bool ℝ := ⟨fun _ a => if a then 1 else 0, fun _ _ _ => 1⟩

theorem coin_stochastic : coin.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [coin]⟩

theorem bellman_coin (V : Unit → ℝ) : bellman coin (1 / 2) V = fun _ => 1 + V () / 2 := by
  funext s
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · cases a <;> simp [qValue, coin] <;> linarith
  · exact le_trans (by simp [qValue, coin]; ring_nf; rfl) (Finset.le_sup' _ (Finset.mem_univ true))

/-- In the concrete run, the loss is `2` and the theorem bounds it by `4`. -/
example (k : ℕ) :
    dist (optimalValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num))
        (policyValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) (fun _ => false)) =
      2 ∧
    dist (optimalValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num))
        (policyValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) (fun _ => false)) ≤
      4 := by
  have hopt : optimalValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num) =
      fun _ => 2 :=
    (eq_optimalValue_of_bellman_eq _ _ _ (by rw [bellman_coin]; norm_num)).symm
  have hval : policyValue coin (1 / 2) coin_stochastic (by norm_num) (by norm_num)
      (fun _ => false) = fun _ => 0 :=
    (eq_policyValue_of_policyBellman_eq _ _ _ _ (funext fun _ => by
      simp [policyBellman, qValue, coin])).symm
  have hdist : dist (fun _ : Unit => (0 : ℝ)) (bellman coin (1 / 2) fun _ => 0) = 1 := by
    rw [bellman_coin, dist_pi_const]
    norm_num [Real.dist_eq]
  have h := (dist_optimalValue_policyValue_ampi_le coin_stochastic (γ := 1 / 2) (by norm_num)
    (by norm_num) (V := fun _ _ => 0) (π := fun _ _ => false) (t := fun _ => {1})
    (w := fun _ _ => 1) (ε := 0) (ε' := 1) (fun _ m hm => by rw [Finset.mem_singleton.1 hm])
    (fun _ _ _ => zero_le_one) (fun _ => by simp)
    (fun _ _ => by rw [bellman_coin]; simp [policyBellman, qValue, coin])
    (fun _ _ => by simp [policyBellman, qValue, coin])).1 k
  refine ⟨?_, h.trans (le_of_eq ?_)⟩
  · rw [hopt, hval, dist_pi_const]
    norm_num [Real.dist_eq]
  · rw [hdist, pow_succ]
    ring

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateModifiedPolicyIteration
