/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PolicyIterationOneFeature
import Mathlib.Tactic

/-!
# Tests for approximate policy iteration with one feature

* `oneState`, `fixed_run`: one state, two actions with the rewards `1` and `2` that stay put, the
  discount `1/2`, the weight `1` and the feature `1`. From the first action the parameter is `2`,
  the greedy policy is the second action, of parameter `4`, and then it stays: the hypotheses of
  the first theorem hold, and the parameters are `2, 4, 4, …`.
* `cycle_nine_tenths`: for the discount `9/10`, the parameters of the two policies of the cycle are
  `10` and `0`, the values of the optimal policy are `10` and `9`, and its approximate value in the
  state of weight `0` is `20`.
* `alternating_run`: the policies that play `0` and `1` in state `0` in turn satisfy the
  hypothesis of the second theorem on the greedy choices, for the discount `9/10`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.MachineLearning.PolicyIterationOneFeature

namespace CSLibExtTest.MachineLearning.PolicyIterationOneFeature

/-! ### Fixed weights: one state -/

-- One state, two actions with the rewards `1` and `2`, both staying put.
noncomputable def oneState : MDP (Fin 1) (Fin 2) ℝ where
  reward _ := ![1, 2]
  prob _ _ _ := 1

-- The weight and the feature `1`.
noncomputable def one : Fin 1 → ℝ := fun _ => 1

theorem tdSlope_oneState (π : Fin 1 → Fin 2) : tdSlope oneState (1 / 2) one one π = 1 / 2 := by
  simp [tdSlope, oneState, one]
  norm_num

theorem tdWeight_oneState (π : Fin 1 → Fin 2) :
    tdWeight oneState (1 / 2) one one π = 2 * ![1, 2] (π 0) := by
  rw [tdWeight, tdSlope_oneState]
  simp [oneState, one]
  ring

-- The run: the first action, then the second one for ever.
def run (k : ℕ) : Fin 1 → Fin 2 := fun _ => if k = 0 then 0 else 1

theorem fixed_run :
    Monotone (fun k => tdWeight oneState (1 / 2) one one (run k)) ∧
      ∃ k₀ < Fintype.card (Fin 1 → Fin 2),
        ∀ k, k₀ ≤ k → tdWeight oneState (1 / 2) one one (run k) =
          tdWeight oneState (1 / 2) one one (run k₀) := by
  have hgreedy : ∀ k s a, qValue oneState (1 / 2) (fun s => tdWeight oneState (1 / 2) one one
      (run k) * one s) s a ≤ qValue oneState (1 / 2) (fun s => tdWeight oneState (1 / 2) one one
        (run k) * one s) s (run (k + 1) s) := by
    intro k s a
    simp only [qValue, run, Nat.add_one_ne_zero, ite_false, oneState]
    fin_cases a <;> simp
  obtain ⟨-, hmono, k₀, hk₀, hconst, -⟩ := fixed_weights_policy_iteration
    (fun s => by simp [one]) (fun π => by rw [tdSlope_oneState]; norm_num) run hgreedy
  exact ⟨hmono, k₀, hk₀, hconst⟩

theorem fixed_run_values (k : ℕ) :
    tdWeight oneState (1 / 2) one one (run k) = if k = 0 then 2 else 4 := by
  rw [tdWeight_oneState]
  by_cases h : k = 0
  · simp [run, h]
  · simp [run, h]
    norm_num

/-! ### Weights of the current policy: the discount `9/10` -/

theorem cycle_nine_tenths :
    tdWeight cycleMDP (9 / 10) (cycleWeights fun _ => 0) cycleFeature (fun _ => 0) = 10 ∧
      tdWeight cycleMDP (9 / 10) (cycleWeights fun _ => 1) cycleFeature (fun _ => 1) = 0 ∧
      policyValue cycleMDP (9 / 10) cycleMDP_stochastic (by norm_num) (by norm_num)
        (fun _ => 0) = ![10, 9] ∧
      tdWeight cycleMDP (9 / 10) (cycleWeights fun _ => 0) cycleFeature (fun _ => 0) *
        cycleFeature 1 = 20 := by
  obtain ⟨-, -, h0, h1, -⟩ := on_policy_weights_cycle (γ := 9 / 10) (by norm_num) (by norm_num)
  obtain ⟨hv, -, -⟩ := on_policy_cycle_values (γ := 9 / 10) (by norm_num) (by norm_num)
  refine ⟨?_, (h1 _ rfl).1, ?_, ?_⟩
  · rw [(h0 _ rfl).1]
    norm_num
  · rw [(hv _ rfl).1]
    ext s
    fin_cases s <;> norm_num
  · rw [(hv _ rfl).2]
    norm_num

-- The policies that play `0` and `1` in state `0` in turn.
def alternating (k : ℕ) : Fin 2 → Fin 2 := fun _ => if Even k then 0 else 1

theorem alternating_run :
    ∀ k s a, qValue cycleMDP (9 / 10) (fun s => tdWeight cycleMDP (9 / 10)
        (cycleWeights (alternating k)) cycleFeature (alternating k) * cycleFeature s) s a ≤
      qValue cycleMDP (9 / 10) (fun s => tdWeight cycleMDP (9 / 10)
        (cycleWeights (alternating k)) cycleFeature (alternating k) * cycleFeature s) s
          (alternating (k + 1) s) := by
  obtain ⟨-, -, h0, h1, -⟩ := on_policy_weights_cycle (γ := 9 / 10) (by norm_num) (by norm_num)
  intro k s a
  have hq1 : ∀ V : Fin 2 → ℝ, ∀ b, qValue cycleMDP (9 / 10) V 1 b = 9 / 10 * V 0 := by
    intro V b
    fin_cases b <;> simp [qValue, cycleMDP, Fin.sum_univ_two]
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      have h := (h0 (alternating k) (by simp [alternating, hk])).2
      fin_cases a
      · simpa [alternating, hk1] using h.le
      · simp [alternating, hk1]
    · have hk1 : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
      have h := (h1 (alternating k) (by simp [alternating, hk])).2
      fin_cases a
      · simp [alternating, hk1]
      · simpa [alternating, hk1] using h.le
  · rw [hq1, hq1]

end CSLibExtTest.MachineLearning.PolicyIterationOneFeature
