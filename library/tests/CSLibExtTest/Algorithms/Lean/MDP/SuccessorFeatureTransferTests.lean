/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SuccessorFeatureTransfer

/-!
# Tests for the loss of transfer with successor features

* The example with `γ = 1/2` and `δ = 1`: the loss is `2γδ / (1 - γ) = 2`.
* A known policy that is optimal for the new task itself, with exact successor features
  (`ε = 0`): the greedy policy is optimal, its loss is at most `0`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SuccessorFeaturesTests

open Cslib.Algorithms.Lean.MarkovDecision.SuccessorFeatures

-- The example with `γ = 1/2` and `δ = 1`: the loss is `2`.
example : ∃ (M : MDP (Fin 3) Bool ℝ) (hM : M.Stochastic) (φ : Fin 3 → Bool → ℝ) (w : ℝ)
    (π : Fin 3 → Bool),
    optimalValue (task M φ w) (1 / 2) hM (by norm_num) (by norm_num) 0 -
      policyValue (task M φ w) (1 / 2) hM (by norm_num) (by norm_num) π 0 = 2 := by
  obtain ⟨M, hM, φ, -, w, -, π, -, -, -, -, h⟩ :=
    exists_transfer_loss_eq (γ := 1 / 2) (δ := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M, hM, φ, w, π, ?_⟩
  rw [h]
  norm_num

variable {S A E ι : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A known policy optimal for the new task, with exact successor features: no loss.
example (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (φ : S → A → E) (πs : ι → S → A) (w : E) (π : S → A)
    (hπ : ∀ s a i, ∃ i', inner ℝ (succFeatures M γ φ (πs i) s a) w ≤
      inner ℝ (succFeatures M γ φ (πs i') s (π s)) w)
    (j : ι) (hj : policyValue (task M φ w) γ hM hγ0 hγ1 (πs j) =
      optimalValue (task M φ w) γ hM hγ0 hγ1) (s : S) :
    optimalValue (task M φ w) γ hM hγ0 hγ1 s - policyValue (task M φ w) γ hM hγ0 hγ1 π s ≤ 0 := by
  have h := ((transfer_loss_le hM hγ0 hγ1 φ).2 πs (fun i => succFeatures M γ φ (πs i)) w 0 π
    (fun i s a => by simp) hπ).2 j w 0 hj (fun s a => by simp) s
  simpa using h

end Cslib.Algorithms.Lean.MarkovDecision.SuccessorFeaturesTests
