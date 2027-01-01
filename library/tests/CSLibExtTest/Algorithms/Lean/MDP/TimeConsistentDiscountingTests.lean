/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TimeConsistentDiscounting
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for time-consistent discounting

* Hyperbolic weights `1 / (t + 1)`, as plans over the horizon `3`: seen from time `0`, the reward
  `8/5` at time `2` (value `8/15`) beats the reward `1` at time `1` (value `1/2`); seen from time
  `1`, the reward `1`, now immediate (value `1`), beats `8/5` after one step (value `4/5`).
* The geometric weights `2^{-t}`: waiting one step never changes the comparison of two rewards.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TimeConsistentDiscountingTests

open Finset Cslib.Algorithms.Lean.MarkovDecision.TimeConsistentDiscounting

-- Hyperbolic weights, as plans: the preference between the two plans reverses after one step.
example :
    let h : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1)
    let u : ℕ → ℝ := fun k => if k = 1 then 1 else 0
    let v : ℕ → ℝ := fun k => if k = 2 then 8 / 5 else 0
    ∑ k ∈ range 3, h k * u k < ∑ k ∈ range 3, h k * v k ∧
      ∑ k ∈ range 3, h k * v (k + 1) < ∑ k ∈ range 3, h k * u (k + 1) := by
  intro h u v
  simp only [h, u, v, sum_range_succ, sum_range_zero]
  constructor <;> norm_num

-- The geometric weights `2^{-t}` never reverse a comparison.
example : ∀ s t : ℕ, ∀ x y : ℝ, 0 < x → 0 < y →
    ((1 / 2 : ℝ) ^ t * y ≤ (1 / 2) ^ s * x ↔
      (1 / 2 : ℝ) ^ (t + 1) * y ≤ (1 / 2) ^ (s + 1) * x) := by
  have h := (time_consistent_tfae (d := fun t => (1 / 2 : ℝ) ^ t)
    fun t => pow_pos (by norm_num) t).out 1 2
  exact h.2 ⟨1 / 2, by norm_num, fun t => by simp⟩

end Cslib.Algorithms.Lean.MarkovDecision.TimeConsistentDiscountingTests
