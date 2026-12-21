/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SoftPolicyImprovement

/-!
# Tests for soft policy improvement

* With `γ = 0`, the regularized value is the one-step regularized reward and the improved policy
  is the tilted policy at the reward, so the theorem compares, in each state, the regularized
  reward of a policy with that of the tilted policy.
* With `γ = 0` and two actions under a uniform reference policy, the regularized value of the
  improved policy is `τ log ((e ^ (r(s, true) / τ) + e ^ (r(s, false) / τ)) / 2)`.
* The improved policy again charges only actions that the reference policy charges, so the step
  can be repeated, and two steps do not decrease the regularized value.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SoftPolicyImprovement

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open StochasticPolicy Cslib.MachineLearning.KLRegularizedReward

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ}

-- With `γ = 0`, the regularized value is the one-step regularized reward.
private theorem klRegularizedValue_zero (hM : M.Stochastic) (πref : S → PMF A) (τ : ℝ)
    (π : StochasticPolicy S A) (s : S) :
    klRegularizedValue M 0 hM le_rfl zero_lt_one πref τ π s =
      policyReward M π s - τ * ∑ a, π.prob s a * Real.log (π.prob s a / (πref s a).toReal) := by
  rw [klRegularizedValue, mrpValue_eq (policyKernel_mem hM π) le_rfl zero_lt_one, zero_mul,
    add_zero]

-- With `γ = 0`, the improved policy is the tilted policy at the reward.
private theorem softImprove_zero_prob (hM : M.Stochastic) (πref : S → PMF A) (τ : ℝ)
    (π : StochasticPolicy S A) (s : S) (a : A) :
    (softImprove M 0 hM le_rfl zero_lt_one πref τ π).prob s a =
      (optimalPolicy (fun p : S × A => M.reward p.1 p.2) πref τ s a).toReal := by
  rw [softImprove_prob]
  congr 3
  funext p
  simp [qValue]

-- Test section: with `γ = 0`, in each state, the regularized reward of `π` is at most that of
-- the tilted policy at the reward.
example (hM : M.Stochastic) (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (π : StochasticPolicy S A)
    (hπ : ∀ s a, πref s a = 0 → π.prob s a = 0) (s : S) :
    policyReward M π s - τ * ∑ a, π.prob s a * Real.log (π.prob s a / (πref s a).toReal) ≤
      ∑ a, (optimalPolicy (fun p : S × A => M.reward p.1 p.2) πref τ s a).toReal * M.reward s a -
        τ * ∑ a, (optimalPolicy (fun p : S × A => M.reward p.1 p.2) πref τ s a).toReal *
          Real.log ((optimalPolicy (fun p : S × A => M.reward p.1 p.2) πref τ s a).toReal /
            (πref s a).toReal) := by
  have h := (soft_policy_improvement hM le_rfl zero_lt_one πref hτ π hπ).1 s
  rw [klRegularizedValue_zero, klRegularizedValue_zero] at h
  simpa only [policyReward, softImprove_zero_prob] using h

-- The uniform law on the two actions `true` and `false`.
private noncomputable def uniformBool : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    simpa using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)

-- Test section: with `γ = 0` and a uniform reference on two actions, the regularized value of
-- the improved policy is `τ log ((e ^ (r(s, true) / τ) + e ^ (r(s, false) / τ)) / 2)`.
example {M : MDP S Bool ℝ} (hM : M.Stochastic) {τ : ℝ} (hτ : 0 < τ)
    (π : StochasticPolicy S Bool) (s : S) :
    klRegularizedValue M 0 hM le_rfl zero_lt_one (fun _ => uniformBool) τ
        (softImprove M 0 hM le_rfl zero_lt_one (fun _ => uniformBool) τ π) s =
      τ * Real.log ((Real.exp (M.reward s true / τ) + Real.exp (M.reward s false / τ)) / 2) := by
  set r : S × Bool → ℝ := fun p => M.reward p.1 p.2
  have hZ : partitionFunction r (fun _ => uniformBool) τ s =
      (Real.exp (M.reward s true / τ) + Real.exp (M.reward s false / τ)) / 2 := by
    simp [partitionFunction, r, uniformBool, PMF.ofFintype_apply]
    ring
  have h := sub_eq_log_partitionFunction_sub_klDiv r (fun _ => uniformBool)
    hτ.ne' s (δ := optimalPolicy r (fun _ => uniformBool) τ s)
    fun a ha => (optimalPolicy_eq_zero_iff _ _ τ s a).2 ha
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, sub_zero, hZ] at h
  rw [klRegularizedValue_zero, ← h]
  simp only [policyReward, softImprove_zero_prob, r]

-- Test section: the improved policy charges only actions that the reference policy charges, so
-- two steps of soft policy improvement do not decrease the regularized value.
example {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πref : S → PMF A) {τ : ℝ}
    (hτ : 0 < τ) (π : StochasticPolicy S A) (hπ : ∀ s a, πref s a = 0 → π.prob s a = 0) :
    klRegularizedValue M γ hM hγ0 hγ1 πref τ π ≤
      klRegularizedValue M γ hM hγ0 hγ1 πref τ
        (softImprove M γ hM hγ0 hγ1 πref τ (softImprove M γ hM hγ0 hγ1 πref τ π)) := by
  have h1 : ∀ s a, πref s a = 0 → (softImprove M γ hM hγ0 hγ1 πref τ π).prob s a = 0 :=
    fun s a ha => by
      rw [softImprove_prob, (optimalPolicy_eq_zero_iff _ πref τ s a).2 ha, ENNReal.toReal_zero]
  exact (soft_policy_improvement hM hγ0 hγ1 πref hτ π hπ).1.trans
    (soft_policy_improvement hM hγ0 hγ1 πref hτ _ h1).1

end CSLibExtTest.Algorithms.Lean.MDP.SoftPolicyImprovement
