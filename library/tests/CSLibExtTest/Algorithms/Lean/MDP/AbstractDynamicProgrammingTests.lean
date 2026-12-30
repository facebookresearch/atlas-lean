/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AbstractDynamicProgramming
import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

/-!
# Abstract dynamic programming: tests

The discounted Markov decision process is a monotone contractive model with unit weights and
modulus the discount factor; its optimality operator is the Bellman operator. The bound of
approximate policy iteration, `optimalValue_sub_policyValue_approxPI_le`, then follows from the
abstract one.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.AbstractDynamicProgrammingTests

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Nonempty A] in
-- The action values of a stochastic process with `0 ≤ γ < 1` form a contractive model.
private theorem isContractiveModel_qValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsContractiveModel (A := fun _ : S => A) (fun s a J => qValue M γ J s a) (fun _ => 1) γ where
  weight_pos _ := one_pos
  nonneg := hγ0
  lt_one := hγ1
  mono s a _ _ h := qValue_mono hM hγ0 h s a
  contract s a J J' c h := by
    have := abs_qValue_sub_le hM hγ0 (V := J) (W := J') (d := c)
      (fun t => by simpa using h t) s a
    simpa using this
  bddAbove s := (Set.finite_range _).bddAbove

-- Its optimality operator is the Bellman operator, and a policy's operator is the policy's.
private theorem abstractBellman_qValue (J : S → ℝ) :
    abstractBellman (A := fun _ : S => A) (fun s a J => qValue M γ J s a) J = bellman M γ J := by
  funext s
  exact (Finset.sup'_univ_eq_ciSup _).symm

/-- The bound `optimalValue_sub_policyValue_approxPI_le` of approximate policy iteration with exact
greedy steps, from the abstract theorem with `ξ = 1`, `α = γ` and `δ = 0`. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : ℕ → S → A} {J : ℕ → S → ℝ}
    {δ : ℝ} (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (k : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        2 * γ * δ / (1 - γ) ^ 2 := by
  have hH := isContractiveModel_qValue hM hγ0 hγ1
  set e₀ := dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0))
  have h := ((abstractDP_iteration_le hH).2 μ (fun k => policyValue M γ hM hγ0 hγ1 (μ k)) J
    (optimalValue M γ hM hγ0 hγ1) δ 0 e₀
    (by rw [abstractBellman_qValue]; exact bellman_optimalValue hM hγ0 hγ1)
    (fun k => policyBellman_policyValue hM hγ0 hγ1 (μ k)) (fun k t => by simpa using hJ k t)
    (fun k t => by
      have := congrFun (hμ k) t
      rw [abstractBellman_qValue, ← this]
      simp [abstractPolicyBellman, policyBellman])
    (fun t => by
      have := dist_le_pi_dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) t
      rw [Real.dist_eq] at this
      simpa using (le_abs_self _).trans this)).1 k s
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hJ 0 s)
  have h1γ : 0 < 1 - γ := by linarith
  have hpow : 0 ≤ γ ^ k := pow_nonneg hγ0 k
  have hpow1 : γ ^ k ≤ 1 := pow_le_one₀ hγ0 hγ1.le
  have hfrac : (1 - γ ^ k) * (2 * γ * δ + 0) / (1 - γ) ^ 2 ≤ 2 * γ * δ / (1 - γ) ^ 2 := by
    rw [add_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hγ0 hδ]
  simp only [mul_one] at h
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.AbstractDynamicProgrammingTests
