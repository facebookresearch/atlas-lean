/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OptimismBonus

/-!
# Tests for optimism from exploration bonuses

* A bonus covering the transition error at the optimal value makes the bonus-augmented model
  optimistic.
* With the true model in place of the augmented one and `ε = 0`, the bound says that the greedy
  policy for the optimal value is optimal.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.OptimismBonus

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M M' : MDP S A ℝ} {γ : ℝ}

-- The bonus form: rewards `r + b`, any stochastic transitions, and a bonus covering the
-- transition error at `V*`.
example (hM : M.Stochastic) (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (b : S → A → ℝ)
    (hr : ∀ s a, M'.reward s a = M.reward s a + b s a)
    (hb : ∀ s a, γ * |∑ y, (M'.prob s a y - M.prob s a y) * optimalValue M γ hM hγ0 hγ1 y| ≤
      b s a) :
    optimalValue M γ hM hγ0 hγ1 ≤ optimalValue M' γ hM' hγ0 hγ1 := by
  refine (optimalValue_le_optimalValue_of_qValue_le hM hM' hγ0 hγ1 fun s a => ?_).1
  set V := optimalValue M γ hM hγ0 hγ1
  have hdiff : ∑ y, M.prob s a y * V y - ∑ y, M'.prob s a y * V y =
      -∑ y, (M'.prob s a y - M.prob s a y) * V y := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hneg : γ * (∑ y, M.prob s a y * V y - ∑ y, M'.prob s a y * V y) ≤ b s a := by
    rw [hdiff]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hγ0).trans (hb s a)
  simp only [qValue, hr]
  nlinarith

-- With `M' = M` and `ε = 0`, the greedy policy for `V*` has value `V*`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue M γ hM hγ0 hγ1 (greedy M γ (optimalValue M γ hM hγ0 hγ1)) =
      optimalValue M γ hM hγ0 hγ1 := by
  obtain ⟨-, h⟩ := optimalValue_le_optimalValue_of_qValue_le hM hM hγ0 hγ1 fun _ _ => le_rfl
  funext s
  obtain ⟨h0, -, h2⟩ := h 0 (fun _ _ => by simp) s
  simp only [zero_div] at h2
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.OptimismBonus
