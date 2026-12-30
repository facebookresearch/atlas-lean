/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.KLRegularizedModifiedPolicyIteration

/-!
# Tests for the errors of KL-regularized modified policy iteration

* Without errors, the loss bounds reduce to
  `(‖q_0‖ + ‖q_K‖ + γ λ C + β₀ / (1 - γ)) / ((1 - γ) K)` and to
  `(‖q_0‖ + max (‖q_0‖, ‖r‖ / (1 - γ)) + γ λ C + β₀ / (1 - γ)) / ((1 - γ) K)`, a constant over `K`.
* For the uniform initial policy, every state has an optimal action whose initial probability is
  at least `exp (-C)` with `C = log |A|`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace CSLibExtTest.Algorithms.Lean.MDP.KLRegularizedModifiedPolicyIteration

/-- **Updates without errors.** With no errors, the loss of the `K`-th policy is at
most `(‖q_0‖ + ‖q_K‖ + γ λ C + β₀ / (1 - γ)) / ((1 - γ) K)`, and at most
`(‖q_0‖ + max (‖q_0‖, ‖r‖ / (1 - γ)) + γ λ C + β₀ / (1 - γ)) / ((1 - γ) K)`. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ lam C β₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam : 0 < lam)
    (q y : ℕ → S × A → ℝ) (π : ℕ → StochasticPolicy S A) (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam))
    (hq : ∀ k, q (k + 1) = y k)
    (hy : ∀ k, (∃ m ≥ 1, y k = (klRegularizedBellman M γ lam (π (k + 1)) (π k))^[m] (q k)) ∨
      klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) = y k)
    (hC : ∀ s, ∃ a, (∀ a', optimalQ M γ hM hγ0 hγ1 (s, a') ≤ optimalQ M γ hM hγ0 hγ1 (s, a)) ∧
      Real.exp (-C) ≤ (π 0).prob s a)
    (hβ₀ : 0 ≤ β₀)
    (hβ₀' : ∀ z, q 0 z - klRegularizedBellman M γ lam (π 1) (π 0) (q 0) z ≤ β₀)
    {K : ℕ} (hK : 1 ≤ K) (s : S) (a : A) :
    optimalQ M γ hM hγ0 hγ1 (s, a) - stochQValue hM hγ0 hγ1 (π K) s a ≤
        (‖q 0‖ + ‖q K‖ + γ * lam * C + β₀ / (1 - γ)) / ((1 - γ) * K) ∧
      optimalQ M γ hM hγ0 hγ1 (s, a) - stochQValue hM hγ0 hγ1 (π K) s a ≤
        (‖q 0‖ + max ‖q 0‖ (‖Function.uncurry M.reward‖ / (1 - γ)) + γ * lam * C +
          β₀ / (1 - γ)) / ((1 - γ) * K) := by
  have h := (kl_modified_policy_iteration_loss_le hM hγ0 hγ1 hlam q y (fun _ => 0) π hπ0 hπ
    (fun k => by rw [hq k, add_zero]) hy hC hβ₀ hβ₀' hK s a).2
  simpa using h

/-- **The uniform initial policy.** If `π₀(a | s) = 1 / |A|` for all states and actions, every
state has an action that maximizes a given function `Q` and has initial probability at least
`exp (-log |A|)`. -/
example {S A : Type} [Fintype A] [Nonempty A] (Q : S × A → ℝ) (π₀ : StochasticPolicy S A)
    (h : ∀ s a, π₀.prob s a = 1 / Fintype.card A) (s : S) :
    ∃ a, (∀ a', Q (s, a') ≤ Q (s, a)) ∧ Real.exp (-Real.log (Fintype.card A)) ≤ π₀.prob s a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => Q (s, a))
    Finset.univ_nonempty
  refine ⟨a, fun a' => ha a' (Finset.mem_univ a'), ?_⟩
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [h, Real.exp_neg, Real.exp_log hn, one_div]

end CSLibExtTest.Algorithms.Lean.MDP.KLRegularizedModifiedPolicyIteration
