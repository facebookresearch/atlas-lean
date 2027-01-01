/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.FlatUCB

/-!
# Tests for Flat UCB

In the binary tree of depth $1$ with leaf bounds $0$ and $1$, the second leaf is allowed and the
first is not; before any round every node has the bound $+\infty$; and for $D = 1$ the level after
one visit is $\beta_1 = \beta/8$. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.MachineLearning.Bandit.TreeSearch

namespace CSLibExtTest.MachineLearning.Bandit.FlatUCBTests

/-- The leaf bounds `0` and `1` on the binary tree of depth `1`. -/
noncomputable def twoLeaves : Fin (2 ^ 1) → WithTop ℝ := fun j => ((j : ℕ) : ℝ)

/-- The second leaf, of the larger bound, is allowed; the first is not. -/
example :
    IsAllowedLeaf (leafMaxBound twoLeaves) 1 ∧ ¬ IsAllowedLeaf (leafMaxBound twoLeaves) 0 := by
  rw [isAllowedLeaf_leafMaxBound_iff, isAllowedLeaf_leafMaxBound_iff]
  refine ⟨fun j => ?_, fun h => ?_⟩
  · fin_cases j <;> simp [twoLeaves]
  · have h1 : ((1 : Fin (2 ^ 1)) : ℕ) = 1 := rfl
    have h0 : ((0 : Fin (2 ^ 1)) : ℕ) = 0 := rfl
    have := WithTop.coe_le_coe.1 (h 1)
    rw [h1, h0] at this
    norm_num at this

/-- Before any round, every node has the bound `+∞`. -/
example (β : ℝ) (h : Cslib.MachineLearning.Bandit.History (2 ^ 2) 0) (v : Node 2 2) :
    flatUCBBound 2 β h v = ⊤ :=
  flatUCBBound_of_visitCount_eq_zero 2 β h (by simp [visitCount])

/-- For `D = 1`, `β₁ = β / 8`. -/
example (β : ℝ) : flatUCBLevel 1 β 1 = β / 8 := by
  norm_num [flatUCBLevel]

end CSLibExtTest.MachineLearning.Bandit.FlatUCBTests
