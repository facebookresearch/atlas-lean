/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RewardToGo

/-!
# Tests for REINFORCE with rewards-to-go

* For a history of one transition, the REINFORCE estimate and the reward-to-go estimate with the
  zero baseline coincide.
* For a history `(s₀, a₀, s₁, a₁, s₂)` of two transitions, the REINFORCE estimate exceeds the
  reward-to-go estimate with the zero baseline by `r(s₀, a₀) ψ(s₁, a₁)`: the first reward times
  the later score, the term whose expectation the conditional mean of the score cancels.
* A family of policies that does not depend on the parameter has score `0`.
* The general statements, applied with horizon `2` and a constant baseline: the policy gradient is
  the expected reward-to-go estimate, and the two estimates have the same expectation. They need
  only differentiability: the score has mean zero also for a constant deterministic policy, all of
  whose other actions have probability `0`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardToGo

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.RewardToGo

variable {S A : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (M : MDP S A ℝ) (π : E → StochasticPolicy S A) (θ : E) (γ : ℝ)

example (s₀ s₁ : S) (a₀ : A) :
    reinforceEstimate M γ π θ 1 ((s₀, a₀, s₁) : History S A 1) =
      rewardToGoEstimate M γ (fun _ _ => 0) π θ 1 (s₀, a₀, s₁) := by
  rw [reinforceEstimate, sum_snoc, rewardToGoEstimate_succ]
  simp [History.discountedReturn, rewardToGoEstimate, History.last]

example (s₀ s₁ s₂ : S) (a₀ a₁ : A) :
    reinforceEstimate M γ π θ 2 (((s₀, a₀, s₁), a₁, s₂) : History S A 2) -
        rewardToGoEstimate M γ (fun _ _ => 0) π θ 2 ((s₀, a₀, s₁), a₁, s₂) =
      M.reward s₀ a₀ • score π θ s₁ a₁ := by
  rw [reinforceEstimate, sum_snoc, sum_snoc, rewardToGoEstimate_succ, rewardToGoEstimate_succ,
    sum_snoc]
  simp only [History.discountedReturn, rewardToGoEstimate, History.last, Finset.univ_eq_empty,
    Finset.sum_empty, pow_zero, pow_one, one_mul, zero_add, zero_smul, sub_zero, add_smul,
    smul_add]
  abel

example (p : StochasticPolicy S A) (s : S) (a : A) : score (fun _ : E => p) θ s a = 0 := by
  simp [score]

example [Fintype A] (σ : S → A) (s : S) :
    ∑ a, (StochasticPolicy.ofDet σ).prob s a • score (fun _ : E => StochasticPolicy.ofDet σ) θ s a =
      0 :=
  sum_prob_smul_score (fun _ : E => StochasticPolicy.ofDet σ) (fun _ _ => differentiableAt_const _)
    s

variable [Fintype S] [Fintype A] [DecidableEq S] (hM : M.Stochastic)
  (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ) (s₀ : S) (c : ℝ)
include hd

example :
    HasGradientAt
      (fun θ' => HistoryPolicy.truncatedDiscountedValue M hM (π θ').toHistoryPolicy s₀ γ 2)
      (∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ 2 h).toReal •
        rewardToGoEstimate M γ (fun _ _ => c) π θ 2 h) θ :=
  hasGradientAt_truncatedDiscountedValue_rewardToGo M π hM hd s₀ γ _ 2

example :
    ∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ 2 h).toReal •
        reinforceEstimate M γ π θ 2 h =
      ∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ 2 h).toReal •
        rewardToGoEstimate M γ (fun _ _ => c) π θ 2 h :=
  sum_law_smul_reinforceEstimate M π hM hd s₀ γ _ 2

end CSLibExtTest.Algorithms.Lean.MDP.RewardToGo
