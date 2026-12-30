/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AnchoredValueIteration

/-!
# Tests for anchored value iteration

* The first steps: `x 1 = x₀` and `x 2 = (2/3) x₀ + (1/3) T x₀`.
* For the two-state exchange with zero reward, no discount and start `(1, 0)`, `x 2 = (2/3, 1/3)`
  and `x 4 = (3/5, 2/5)`.
* With `T` the identity, the anchored iterates are constant.
* At `k = 0` the bound reads `‖x₀ - T x₀‖ ≤ 4 ‖x₀ - x*‖`.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.AnchoredValueIteration

/-! ### The first steps -/

-- The first anchored iterate is the start.
example {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (x₀ : X) :
    anchoredIter T x₀ 1 = x₀ := by
  simp [anchoredIter]

-- The second one is `(2/3) x₀ + (1/3) T x₀`.
example {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (x₀ : X) :
    anchoredIter T x₀ 2 = (2 / 3 : ℝ) • x₀ + (1 / 3 : ℝ) • T x₀ := by
  simp [anchoredIter]
  norm_num

/-! ### Two states that exchange their places -/

-- `x 2 = (2/3, 1/3)` and `x 4 = (3/5, 2/5)`.
example : anchoredIter (bellman swapMDP 1) ![1, 0] 2 = ![2 / 3, 1 / 3] ∧
    anchoredIter (bellman swapMDP 1) ![1, 0] 4 = ![3 / 5, 2 / 5] := by
  have h1 := ((swap_valueIteration_anchored).2 1).1
  have h2 := ((swap_valueIteration_anchored).2 2).1
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! ### The identity -/

-- With `T` the identity, every anchored iterate is the start.
example {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ : X) (k : ℕ) :
    anchoredIter id x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [anchoredIter, ih, id]
    rw [← add_smul]
    simp

/-! ### The bound at `k = 0` -/

-- At `k = 0` the residual is at most `4 ‖x₀ - x*‖`.
example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X → X}
    (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {xs : X} (hxs : T xs = xs) (x₀ : X) :
    ‖x₀ - T x₀‖ ≤ 4 * ‖x₀ - xs‖ := by
  have h := (anchoredIter_residual_le hT hxs x₀ 0).2
  norm_num [anchoredIter] at h
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.AnchoredValueIteration
