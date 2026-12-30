/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyBlackwellOptimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Blackwell optimality against history-dependent policies

A two-state example where a policy optimal near one must sacrifice immediate reward.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.HistoryPolicyBlackwellOptimalityTests

open Cslib.Algorithms.Lean.MarkovDecision

-- At false one can stay for reward 1 or move for reward 0 to an absorbing state paying 2.
private def invest : MDP Bool Bool ℝ where
  reward s a := if s then 2 else if a then 0 else 1
  prob s a t := if t = (s || a) then 1 else 0

private theorem invest_stochastic : invest.Stochastic := by
  constructor
  · intro s a t
    simp only [invest]
    split <;> norm_num
  · intro s a
    simp [invest]

private theorem scaled_value (π : Bool → Bool) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ) * policyValue invest γ invest_stochastic hγ0 hγ1 π false =
      if π false then 2 * γ else 1 := by
  have h := policyBellman_policyValue invest_stochastic hγ0 hγ1 π
  have h₀ := congrFun h false
  have h₁ := congrFun h true
  cases ha : π false <;> simp [policyBellman, qValue, invest, ha] at h₀ h₁ ⊢ <;> nlinarith

-- A policy dominating all history-dependent policies near one must invest. At γ = 0 it
-- strictly loses to staying, so the interval cannot be replaced by [0, 1).
example : ∃ (π : Bool → Bool) (γ₀ : ℝ), γ₀ ∈ Set.Ico 0 1 ∧
    (∀ γ ∈ Set.Ioo γ₀ 1, ∀ σ : HistoryPolicy (fun _ : Bool => (Set.univ : Set Bool)),
      ∀ s, HistoryPolicy.discountedValue invest invest_stochastic σ s γ ≤
        HistoryPolicy.discountedValue invest invest_stochastic (HistoryPolicy.ofStationary π) s γ) ∧
    policyValue invest 0 invest_stochastic le_rfl zero_lt_one π false <
      policyValue invest 0 invest_stochastic le_rfl zero_lt_one (fun _ => false) false := by
  obtain ⟨π, γ₀, h₀, hπ⟩ := HistoryPolicy.exists_blackwell_optimal_policy invest_stochastic
  refine ⟨π, γ₀, h₀, fun γ hγ => hπ γ hγ _, ?_⟩
  obtain ⟨γ, hγ, hγ1⟩ := exists_between (max_lt h₀.2 (show (1 : ℝ) / 2 < 1 by norm_num))
  obtain ⟨hγ', hhalf⟩ := max_lt_iff.mp hγ
  have hγ0 := h₀.1.trans hγ'.le
  have h := hπ γ ⟨hγ', hγ1⟩ _ (HistoryPolicy.ofStationary fun _ => true) false
  rw [HistoryPolicy.discountedValue_ofStationary _ _ _ hγ0 hγ1,
    HistoryPolicy.discountedValue_ofStationary _ _ _ hγ0 hγ1] at h
  have hscaled := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hγ1.le)
  rw [scaled_value, scaled_value] at hscaled
  have ha : π false = true := by
    cases ha : π false
    · simp [ha] at hscaled
      linarith
    · rfl
  have hπ₀ := scaled_value π (γ := 0) le_rfl zero_lt_one
  have hstay := scaled_value (fun _ => false) (γ := 0) le_rfl zero_lt_one
  simp [ha] at hπ₀ hstay
  rw [hπ₀, hstay]
  exact zero_lt_one

end CSLibExtTest.Algorithms.Lean.MDP.HistoryPolicyBlackwellOptimalityTests
