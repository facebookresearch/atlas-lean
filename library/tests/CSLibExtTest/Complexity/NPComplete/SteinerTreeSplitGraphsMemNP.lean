/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsMemNP

/-!
# Tests for the split graph certificate
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeSplitGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs

private def path : Edges := [(0, 1, 1), (2, 1, 1)]

-- The middle vertex alone works. The two endpoints cover all edges but are not a clique.
example : check 3 path [2, 1, 0] [1] = true := by decide
example : check 3 path [0, 1, 2] [0, 2] = false := by decide

-- A dominating clique need not cover every edge.
example : check 3 ((2, 0, 1) :: path) [0, 1, 2] [1] = false := by decide

-- An isolated vertex cannot be hidden by repeating another vertex.
example : check 4 path [0, 1, 2, 3] [1] = false := by decide
example : check 4 path [0, 1, 2, 2] [1] = false := by decide
example : check 2 [(0, 1, 2)] [0, 1] [0] = false := by decide
example : check 0 [] [] [] = false := by decide
example : check 1 [] [0] [0] = true := by decide

example : steinerTreeSplitGraphsDec (bitEncode ((1, [], [], 0) : SteinerTreeInstance)) = true := by
  classical
  simp only [steinerTreeSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨sound (V := [0]) (C := [0]) ?_ (by decide), ?_⟩
  · simp [MetaMathlibExt.Complexity.NPComplete.SteinerTree.WellFormed]
  · exact ⟨[], .refl _, by simp, by simp, by simp⟩

example : steinerTreeSplitGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeSplitGraphsDec, h]

example : steinerTreeSplitGraphsDec ∈ Cslib.Complexity.NP := steinerTreeSplitGraphs_mem_NP

end CSLibExtTest.Complexity.NPComplete.SteinerTreeSplitGraphsMemNP
