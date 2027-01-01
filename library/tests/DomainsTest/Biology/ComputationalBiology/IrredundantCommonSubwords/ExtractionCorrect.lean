/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.ExtractionCorrect

/-! # Tests for the extraction of irredundant common subwords -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.IrredundantCommonSubwords.ExtractionCorrect

open WantedExt.Biology.IrredundantCommonSubwordsWanted
open Domains.Biology.ComputationalBiology.IrredundantCommonSubwords

-- Two small strings have a compact generalized suffix tree.
example : ∃ t : Array TreeNode, GeneralizedSuffixTree [1, 2, 1] [2, 1] t :=
  exists_generalizedSuffixTree

-- On such a tree the machine reaches phase eight within its transition bound.
example (t : Array TreeNode) (hT : GeneralizedSuffixTree [1, 2, 1] [2, 1] t) :
    (extract t [1, 2, 1].length [2, 1].length).1.phase = 8 ∧
      (extract t [1, 2, 1].length [2, 1].length).2 ≤
        32 * ([1, 2, 1].length + [2, 1].length + 1) := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hT.extract_spec
  exact ⟨h1, h6⟩

-- Its output words are the irredundant common subwords.
example (t : Array TreeNode) (hT : GeneralizedSuffixTree [1, 2, 1] [2, 1] t) (w : List ℕ) :
    w ∈ irredundantSubwords [1, 2, 1] [2, 1] ↔
      ∃ v ∈ (extract t [1, 2, 1].length [2, 1].length).1.output,
        nodeWord [1, 2, 1] [2, 1] t v = w := by
  obtain ⟨-, -, -, -, h5, -, -⟩ := hT.extract_spec
  exact h5 w

-- A tree has at most `2 * (|s₁| + |s₂|) + 3` nodes.
example (t : Array TreeNode) (hT : GeneralizedSuffixTree [1, 2, 1] [2, 1] t) :
    t.size ≤ 13 :=
  hT.size_le

-- The deepest mixed ancestor of the leaf of a suffix has depth the matching statistic.
example (t : Array TreeNode) (hT : GeneralizedSuffixTree [1, 2, 1] [2, 1] t) :
    (t.getD (bestNode t (leafNode t false 0)) default).depth =
      matchingStatistic [1, 2, 1] [2, 1] 0 :=
  hT.depth_first (Nat.zero_le _)

end DomainsTest.Biology.ComputationalBiology.IrredundantCommonSubwords.ExtractionCorrect
