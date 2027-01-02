/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SoftmaxPolicyGradientLojasiewicz

/-!
# Tests for the non-uniform Łojasiewicz inequality for softmax policy gradient

* The two bounds chain: the suboptimality times `c` is at most `C √|S| ‖g‖₂`.
* `c = min_s π(σ s | s)` is positive, so a vanishing softmax gradient forces
  `∑ s₀, ρ s₀ V^π(s₀) = ∑ s₀, ρ s₀ V*(s₀)` under the occupancy condition.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.SoftmaxPolicyGradientLojasiewiczTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  {M : MDP S A ℝ} {γ : ℝ}

-- The two bounds chain.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s)
    (θ : S → A → ℝ) (σ : S → A)
    (hσ : policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1) {C c : ℝ} (hC : 0 ≤ C)
    (hd : ∀ s, ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s ≤
      C * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s)
    (hc : ∀ s, c ≤ (softmax θ).prob s (σ s)) :
    c * ∑ s₀, ρ s₀ *
        (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 (softmax θ) s₀) ≤
      C * √(Fintype.card S) * √(∑ s, ∑ a, softmaxPolicyGradient hM hγ0 hγ1 μ θ s a ^ 2) := by
  obtain ⟨h1, h2⟩ := softmax_suboptimality_le_policyGradient hM hγ0 hγ1 μ ρ hρ θ σ hσ hC hd hc
  exact h1.trans h2

-- A vanishing gradient forces optimality on average, with `c = min_s π(σ s | s) > 0`.
example [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ ρ : S → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (θ : S → A → ℝ) (σ : S → A)
    (hσ : policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ s, ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s ≤
      C * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s)
    (hg : ∀ s a, softmaxPolicyGradient hM hγ0 hγ1 μ θ s a = 0) :
    ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 (softmax θ) s₀ =
      ∑ s₀, ρ s₀ * optimalValue M γ hM hγ0 hγ1 s₀ := by
  set c := Finset.univ.inf' Finset.univ_nonempty fun s => (softmax θ).prob s (σ s)
  have hc : ∀ s, c ≤ (softmax θ).prob s (σ s) := fun s => Finset.inf'_le _ (Finset.mem_univ s)
  have hcpos : 0 < c := (Finset.lt_inf'_iff _).2 fun s _ => softmax_prob_pos θ s (σ s)
  have h := (softmax_suboptimality_le_policyGradient hM hγ0 hγ1 μ ρ hρ θ σ hσ hC hd hc).1
  simp only [hg, abs_zero, Finset.sum_const_zero, mul_zero] at h
  have hnn : 0 ≤ ∑ s₀, ρ s₀ *
      (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 (softmax θ) s₀) :=
    Finset.sum_nonneg fun s₀ _ => mul_nonneg (hρ s₀)
      (sub_nonneg.2 (stochValue_le_optimalValue hM hγ0 hγ1 _ s₀))
  have h0 : ∑ s₀, ρ s₀ *
      (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 (softmax θ) s₀) = 0 :=
    le_antisymm (by nlinarith) hnn
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0
  exact h0.symm

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.SoftmaxPolicyGradientLojasiewiczTest
