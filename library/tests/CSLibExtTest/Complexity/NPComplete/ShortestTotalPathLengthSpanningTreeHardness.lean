/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeHardness
import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-! # Tests for the reduction to shortest total path length spanning tree -/

namespace CSLibExtTest.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

-- The same reduction handles a single literal, conflicting requirements on that literal,
-- and a truncated formula encoding.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    shortestTotalPathLengthSpanningTreeDec (f (encodeCNF [[(2, false)]])) = true ∧
    shortestTotalPathLengthSpanningTreeDec (f (encodeCNF [[(2, false)], [(2, true)]])) = false ∧
    shortestTotalPathLengthSpanningTreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_shortestTotalPathLengthSpanningTree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hy
    obtain ⟨v, hv⟩ := (DenseSAT.ToBinary.satDec_encodeCNF _).mp hy
    have h₀ : v 2 = false := by simpa using hv [(2, false)] (by simp)
    have h₁ : v 2 = true := by simpa using hv [(2, true)] (by simp)
    simp [h₀] at h₁
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

example : NPComplete shortestTotalPathLengthSpanningTreeDec :=
  NPComplete.mk shortestTotalPathLengthSpanningTree_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_shortestTotalPathLengthSpanningTree)

end CSLibExtTest.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeHardness
