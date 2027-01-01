/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CompatibleFunctionApproximation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for compatible function approximation

* The two theorems together: for softmax policies, the general theorem applies with the
  advantage as compatible weights, so the derivative of the softmax objective is
  `(1 - γ)⁻¹ F(A^{π_θ}, ·)`.
* At the zero logits, the uniform policy, the compatible feature is
  `ψ(s, a) v = v(s, a) - (∑ b, v(s, b)) / |A|`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.CompatibleFunctionApproximation

open Cslib.Algorithms.Lean.MarkovDecision Simplex StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

-- Test section: the general theorem, applied to softmax policies with the advantage as weights.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) :
    HasFDerivAt (fun θ' : S → A → ℝ => policyObjective hM hγ0 hγ1 μ (softmax θ'))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s) •
        ∑ a, ((softmax θ).prob s a *
          fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ
            (advantage hM hγ0 hγ1 (softmax θ))) •
          fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ) θ := by
  obtain ⟨hdiff, -, hw, -⟩ := softmax_compatible hM hγ0 hγ1 μ θ
  -- the probabilities are the exponentials of the log-probabilities
  have hD : ∀ s a, HasFDerivAt (fun θ' : S → A → ℝ => (softmax θ').prob s a)
      (Real.exp (Real.log ((softmax θ).prob s a)) •
        fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ) θ := by
    intro s a
    have h := HasFDerivAt.exp (hdiff s a).hasFDerivAt
    have hf : (fun θ' : S → A → ℝ => Real.exp (Real.log ((softmax θ').prob s a))) =
        fun θ' => (softmax θ').prob s a :=
      funext fun θ' => Real.exp_log (softmax_prob_pos θ' s a)
    rwa [hf] at h
  exact hasFDerivAt_policyObjective_of_compatible hM hγ0 hγ1 μ hD (softmax_prob_pos θ) hw

-- Test section: the compatible feature of the uniform policy.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : S → ℝ) (s : S) (a : A)
    (v : S → A → ℝ) :
    fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) 0 v =
      v s a - (∑ b, v s b) / Fintype.card A := by
  rw [(softmax_compatible hM hγ0 hγ1 μ 0).2.1 s a v]
  simp only [softmax_zero_prob, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

end CSLibExtTest.Algorithms.Lean.MDP.CompatibleFunctionApproximation
