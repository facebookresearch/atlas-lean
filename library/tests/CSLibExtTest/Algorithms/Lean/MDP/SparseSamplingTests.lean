/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SparseSampling
import Mathlib.Tactic

/-!
# Tests for sparse sampling

* One state, two actions with rewards `1` and `0`, `γ = 1/2`, width `1`: every tree of depth `2`
  gives the estimate `3/2 = 1 + 1/2`, the two-step value.
* With `γ = 1/2` and depth `2`, the thresholds are `3 ε / 4` and `3 ε / 4 + B / 4`, the probability
  bound is `2 |A| (1 + |A| m) exp (-2 m ε² / B²)`, and the replanning policy loses at most
  `3 ε + B + 4 |A| (1 + |A| m) exp (-2 m ε² / B²) B`.
-/

open Finset
open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.SparseSampling

-- One state and two actions, with rewards `1` and `0`.
private def twoArms : MDP Unit Bool ℝ := ⟨fun _ a => if a then 1 else 0, fun _ _ _ => 1⟩

-- Every tree of depth `2` and width `1` gives the two-step value `3/2`.
example (ω : SampleTree Unit Bool 1 2) : sparseValue twoArms (1 / 2) 2 () ω = 3 / 2 := by
  simp only [sparseValue, twoArms, Fintype.univ_bool, Fin.sum_univ_one]
  norm_num [sup'_insert]

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]

-- With `γ = 1/2` and depth `2`, the estimate is within `3 ε / 4 + B / 4` of the optimal value
-- except on trees of probability at most `2 |A| (1 + |A| m) exp (-2 m ε² / B²)`.
example {M : MDP S A ℝ} (hM : M.Stochastic) {B : ℝ}
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - 1 / 2) * B) (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (s : S) :
    ∑ ω ∈ univ.filter (fun ω : SampleTree S A m 2 => 3 * ε / 4 + B / 4 <
        |sparseValue M (1 / 2) 2 s ω - optimalValue M (1 / 2) hM (by norm_num) (by norm_num) s|),
      treeMass M 2 s ω ≤
        2 * Fintype.card A * (1 + Fintype.card A * m) * Real.exp (-2 * m * ε ^ 2 / B ^ 2) := by
  obtain ⟨-, -, -, h⟩ := sparseSampling_error hM (by norm_num) (by norm_num) hr m hε 1 s
  have hthr : ε * (1 / 2) * (1 - (1 / 2) ^ (1 + 1)) / (1 - 1 / 2) + (1 / 2) ^ (1 + 1) * B =
      3 * ε / 4 + B / 4 := by ring
  rw [hthr] at h
  refine h.trans (le_of_eq ?_)
  simp only [sum_range_succ, range_one, sum_singleton, pow_zero, pow_one]
  ring

-- With `γ = 1/2` and depth `2`, the replanning policy loses at most
-- `3 ε + B + 4 |A| (1 + |A| m) exp (-2 m ε² / B²) B`.
example {M : MDP S A ℝ} (hM : M.Stochastic) {B : ℝ}
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - 1 / 2) * B) (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (sel : S → SampleTree S A m 2 → A)
    (hsel : ∀ s ω a, sparseQ M (1 / 2) 1 s ω a ≤ sparseQ M (1 / 2) 1 s ω (sel s ω)) :
    ∃ hπ : IsRowStochastic (replanningPolicy M sel), ∀ s,
      optimalValue M (1 / 2) hM (by norm_num) (by norm_num) s -
          stochPolicyValue M (1 / 2) hM (by norm_num) (by norm_num) (replanningPolicy M sel) hπ s ≤
        3 * ε + B + 4 * Fintype.card A * (1 + Fintype.card A * m) *
          Real.exp (-2 * m * ε ^ 2 / B ^ 2) * B := by
  obtain ⟨hπ, h⟩ := sparseSampling_replanning hM (by norm_num) (by norm_num) hr m hε 1 sel hsel
  refine ⟨hπ, fun s => (h s).trans (le_of_eq ?_)⟩
  norm_num [sum_range_succ]
  ring

end CSLibExtTest.Algorithms.Lean.MDP.SparseSampling
