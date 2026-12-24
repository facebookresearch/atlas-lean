/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphColoringFourKOneNetFreeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open GraphColoring (GraphColoringInstance Graph)

example : graphColoringFourKOneNetFreeDec ∈ Cslib.Complexity.NP :=
  graphColoringFourKOneNetFree_mem_NP

-- After choosing 0, the lower bound 1 is blocked. Its successor 2 and the next two
-- vertices are all absent from the edge list. With one fewer vertex there is no room.
example : ∃ t : List Bool → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime t ∧
    t (bitEncode ((5, [(0, 1)], 2) : GraphColoringInstance)) = true ∧
    t (bitEncode ((4, [(0, 1)], 2) : GraphColoringInstance)) = false := by
  obtain ⟨t, ht, h⟩ := independent_test 4
  refine ⟨t, ht, (h _ _ (bitDecode_bitEncode _)).mpr ?_, ?_⟩
  · apply (pick_iff _ 4).mp
    exact ⟨{0, 2, 3, 4}, by decide, by decide, by unfold Apart; decide⟩
  · rw [← Bool.not_eq_true, h _ _ (bitDecode_bitEncode _)]
    rintro ⟨g⟩
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective g.injective 0
    obtain ⟨b, hb⟩ := Finite.surjective_of_injective g.injective 1
    have hab := g.map_adj_iff (v := a) (w := b)
    rw [ha, hb, SimpleGraph.bot_adj] at hab
    exact hab.mp (by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      decide)

-- A color bound larger than the vertex count fails even for an edgeless singleton.
example : graphColoringFourKOneNetFreeDec (bitEncode ((1, [], 2) : GraphColoringInstance)) =
    false := by
  simp [graphColoringFourKOneNetFreeDec, bitDecode_bitEncode, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree
