/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NilpotentHirschLengthAbelianRank

/-!
# Extracting a group beyond a prescribed rank threshold
-/

open MathlibExt.GroupTheory.NilpotentHirschLengthAbelianRankKourovka8Problem76Wanted

example (N : ℕ) :
    ∃ (c : ℝ) (n : ℕ) (G : Type) (_ : Group G), 0 < c ∧ N ≤ n ∧ Group.FG G ∧
      Group.IsNilpotent G ∧ AbelianSubgroupsRankLE G n ∧
      ∃ h : ℕ, c * (n : ℝ) ^ 2 ≤ h ∧ HirschLengthGE G h := by
  obtain ⟨c, hc, h⟩ := nilpotentHirschLengthQuadraticLowerBound_holds
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 h
  obtain ⟨G, grp, hg⟩ := hn₀ (max N n₀) (le_max_right ..)
  exact ⟨c, max N n₀, G, grp, hc, le_max_left .., hg⟩
