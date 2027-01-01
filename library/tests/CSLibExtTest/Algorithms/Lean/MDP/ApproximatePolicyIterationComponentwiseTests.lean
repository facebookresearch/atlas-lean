/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIterationComponentwise
import Mathlib.Tactic

/-! # Checks for the componentwise error propagation of approximate policy iteration -/

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximatePolicyIterationComponentwise

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (mrpValue mrpValue_mono mrpValue_const
  mrpValue_smul)
open Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
variable {M : MDP S A ℝ} {γ : ℝ}

-- With exact evaluation, item 1 is policy improvement: the greedy policy is at least as good.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ μ' πstar : S → A}
    (hgreedy : policyBellman M γ μ' (policyValue M γ hM hγ0 hγ1 μ) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 μ))
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) :
    policyValue M γ hM hγ0 hγ1 μ ≤ policyValue M γ hM hγ0 hγ1 μ' := by
  have h := (approxPI_step_le_componentwise hM hγ0 hγ1 μ _ hgreedy hstar).1
  simp only [sub_self, mulVec_zero] at h
  rw [← mrpValue_smul] at h
  have h0 := mrpValue_const (transitionMatrix_mem_rowStochastic hM μ') hγ0 hγ1 0
  simp only [zero_div] at h0
  rw [smul_zero, show (0 : S → ℝ) = fun _ => 0 from rfl, h0] at h
  exact fun s => sub_nonpos.1 (h s)

-- With exact evaluation, item 2 is the componentwise contraction of policy iteration.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ μ' πstar : S → A}
    (hgreedy : policyBellman M γ μ' (policyValue M γ hM hγ0 hγ1 μ) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 μ))
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) :
    optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 μ' ≤
      γ • (transitionMatrix M πstar *ᵥ
        (optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 μ)) := by
  have h := (approxPI_step_le_componentwise hM hγ0 hγ1 μ _ hgreedy hstar).2
  have h0 : mrpValue (transitionMatrix M μ') (transitionMatrix_mem_rowStochastic hM μ') hγ0 hγ1
      (0 : S → ℝ) = 0 := by
    have := mrpValue_const (transitionMatrix_mem_rowStochastic hM μ') hγ0 hγ1 0
    simp only [zero_div] at this
    exact this
  simp only [sub_self, mulVec_zero, smul_zero, h0, add_zero] at h
  exact h

-- An evaluation error at most `δ` in every state gives back the sup-norm loss `2 γ δ / (1 - γ)`
-- of one step.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ μ' πstar : S → A} {J : S → ℝ}
    {δ : ℝ} (hJ : ∀ s, |J s - policyValue M γ hM hγ0 hγ1 μ s| ≤ δ)
    (hgreedy : policyBellman M γ μ' J = bellman M γ J)
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) (s : S) :
    policyValue M γ hM hγ0 hγ1 μ s - policyValue M γ hM hγ0 hγ1 μ' s ≤
      γ * (2 * δ / (1 - γ)) := by
  set e := J - policyValue M γ hM hγ0 hγ1 μ
  have hP := transitionMatrix_mem_rowStochastic hM μ'
  -- a row of a transition matrix averages `e` within `[-δ, δ]`
  have hrow : ∀ (σ : S → A) (t : S), |(transitionMatrix M σ *ᵥ e) t| ≤ δ := by
    intro σ t
    have hsum : ∑ t', M.prob t (σ t) t' = 1 := hM.2 t (σ t)
    simp only [mulVec, dotProduct, transitionMatrix, of_apply]
    calc |∑ t', M.prob t (σ t) t' * e t'| ≤ ∑ t', |M.prob t (σ t) t' * e t'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t', M.prob t (σ t) t' * δ := Finset.sum_le_sum fun t' _ => by
          rw [abs_mul, abs_of_nonneg (hM.1 t (σ t) t')]
          exact mul_le_mul_of_nonneg_left (hJ t') (hM.1 t (σ t) t')
      _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hx : (transitionMatrix M μ' - transitionMatrix M μ) *ᵥ e ≤ fun _ => 2 * δ := by
    intro t
    rw [sub_mulVec, Pi.sub_apply]
    linarith [(abs_le.1 (hrow μ' t)).2, (abs_le.1 (hrow μ t)).1]
  have hR := mrpValue_mono hP hγ0 hγ1 hx
  rw [mrpValue_const] at hR
  have h := (approxPI_step_le_componentwise hM hγ0 hγ1 μ J hgreedy hstar).1 s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hR s) hγ0)

end CSLibExtTest.Algorithms.Lean.MDP.ApproximatePolicyIterationComponentwise
