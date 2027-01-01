/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TriangleFreeIndependentSetMemNP

/-!
# Tests for INDEPENDENT SET on triangle-free graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.TriangleFreeIndependentSetMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

-- A path on four vertices has the independent set of its first and third vertices; a proper
-- colouring with two colours shows that it has no triangle.
example : triangleFreeIndependentSetDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 2) : TriangleFreeIndependentSetInstance)) =
      true := by
  simp only [triangleFreeIndependentSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, {0, 2}, by decide, ?_⟩
  · refine SimpleGraph.Colorable.cliqueFree (n := 2) ⟨SimpleGraph.Coloring.mk
      (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)) ?_⟩ (by decide)
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  · simp only [SimpleGraph.isIndepSet_iff, Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj]
    decide

-- A triangle is not a well-formed instance.
example : triangleFreeIndependentSetDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : TriangleFreeIndependentSetInstance)) =
      false := by
  simp only [triangleFreeIndependentSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hc, -⟩, -⟩
  apply hc {0, 1, 2}
  simp [SimpleGraph.is3Clique_triple_iff, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]

-- The star with centre 0 and four leaves has no independent set of five vertices, as the centre
-- is adjacent to every leaf.
example : triangleFreeIndependentSetDec
    (bitEncode ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 5) : TriangleFreeIndependentSetInstance)) =
      false := by
  simp only [triangleFreeIndependentSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, hs, hind⟩
  have huniv : s = Finset.univ := Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s)
    (by simpa using hs))
  subst huniv
  exact hind (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr (Finset.mem_univ 1))
    (by decide) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj])

-- An edge listed in both directions makes the instance malformed.
example : triangleFreeIndependentSetDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : TriangleFreeIndependentSetInstance)) = false := by
  simp [triangleFreeIndependentSetDec, WellFormed]

example : triangleFreeIndependentSetDec [] = false := rfl

example : triangleFreeIndependentSetDec ∈ Cslib.Complexity.NP := triangleFreeIndependentSet_mem_NP

end CSLibExtTest.Complexity.NPComplete.TriangleFreeIndependentSetMemNP
