/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.BAST

/-!
# Tests for BAST

The two child nodes of the root of the binary tree of depth $1$ are its two leaves; before any round
every node has the bound $+\infty$; and for $D = 1$ the confidence term after one visit is
$c_1 = \sqrt{\log(12/\beta)/2}$. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.MachineLearning.Bandit.TreeSearch Cslib.MachineLearning.Bandit.TreeSearch.Node

namespace CSLibExtTest.MachineLearning.Bandit.BASTTests

/-- The child nodes of the root of the binary tree of depth `1` are its leaves. -/
example : childNode (root : Node 2 1) (by simp [root]) 0 = leaf 0 ∧
    childNode (root : Node 2 1) (by simp [root]) 1 = leaf 1 := by
  constructor <;> rfl

/-- Before any round, every node has the bound `+∞`. -/
example (β : ℝ) (δ : ℕ → ℝ) (h : Cslib.MachineLearning.Bandit.History (2 ^ 2) 0)
    (v : Node 2 2) : treeBound (bastBound 2 β δ) h v = ⊤ := by
  simp [treeBound, visitCount]

/-- For `D = 1`, `c₁ = √(log (12 / β) / 2)`. -/
example (β : ℝ) : bastRadius 1 β 1 = √(Real.log (12 / β) / 2) := by
  norm_num [bastRadius]

end CSLibExtTest.MachineLearning.Bandit.BASTTests
