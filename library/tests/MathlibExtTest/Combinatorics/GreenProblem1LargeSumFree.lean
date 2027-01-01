/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GreenProblem1LargeSumFree
import MathlibExt.Combinatorics.GreenProblem1LargeSumFree.SievedMiddleThird

/-! # Tests for `MathlibExt.Combinatorics.GreenProblem1LargeSumFree` -/

namespace MathlibExtTest.GreenProblem1LargeSumFree

open MathlibExt.Combinatorics.LargeSumFreeSubsets
open MathlibExt.Combinatorics.GreenProblem1LargeSumFreeWanted

-- Test section: the signed set of `{1, 2}` has the four elements `1`, `2`, `-1` and `-2`.
example : signedSet {1, 2} = {1, 2, -1, -2} := by decide

example : signedSet ∅ = ∅ := by decide

-- Test section: the exponential sum of the empty set is zero, and that of `{0}` is one.
example : expSum ∅ = 0 := by simp [expSum]

example (x : AddCircle (2 * Real.pi)) : expSum {0} x = 1 := by simp [expSum]

-- Test section: the first grid point is zero.
example (p : ℕ) : gridPoint p 0 = 0 := by simp [gridPoint]

-- Test section: from the theorem, every large set of positive integers has a sum-free subset with
-- more than a third of its elements.
example : ∃ N : ℕ, ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → N ≤ A.card →
    ∃ B ⊆ A, MetaMathlibExt.IsSumFree B ∧ (A.card : ℝ) / 3 < B.card := by
  obtain ⟨ω, hω, h⟩ := conjecture_holds
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω.eventually_gt_atTop 0)
  refine ⟨N, fun A hA hn => ?_⟩
  obtain ⟨B, hB, hf, hc⟩ := h A hA
  exact ⟨B, hB, hf, by linarith [hN _ hn]⟩

end MathlibExtTest.GreenProblem1LargeSumFree
