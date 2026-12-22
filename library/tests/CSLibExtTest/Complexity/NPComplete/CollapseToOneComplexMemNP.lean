/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CollapseToOneComplexMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

example : collapseToOneComplexDec ∈ Cslib.Complexity.NP := collapseToOneComplex_mem_NP

private def triangle : State := [[], [0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]]

private def edge : State := [[], [0], [1], [0, 1]]

-- The successor may come first. Removing the free vertex deletes all its cofaces.
example : Valid (complex [[0, 1, 2]]) [edge, triangle] := by
  refine ⟨⟨triangle, by simp, by decide⟩, ?_⟩
  intro k hk ht
  rcases List.mem_cons.mp hk with rfl | hk
  · exact (ht (by decide)).elim
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨edge, List.mem_cons_self, {2}, by unfold IsFreeFace IsFacet; decide, by decide⟩

-- Repeating the same complex cannot provide progress above dimension one.
example : ¬ Valid (faces triangle) [triangle, triangle] := by
  intro h
  obtain ⟨l, hl, hs⟩ := h.2 triangle List.mem_cons_self (by decide)
  have he : l = triangle := by simpa using hl
  subst l
  exact (smaller hs).2 le_rfl

-- Listing only the generating edge omits its proper subfaces.
example : ¬ Valid (complex [[0, 1]]) [[[0, 1]]] := by
  rintro ⟨⟨k, hk, he⟩, _⟩
  obtain rfl := List.mem_singleton.mp hk
  exact (by decide : faces [[0, 1]] ≠ complex [[0, 1]]) he

end MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex
