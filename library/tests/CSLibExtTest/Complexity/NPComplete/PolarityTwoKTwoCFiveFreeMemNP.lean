/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeMemNP

/-! # Tests for polarity on small graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

example : polarityTwoKTwoCFiveFreeDec ∈ Cslib.Complexity.NP :=
  polarityTwoKTwoCFiveFree_mem_NP

-- The path `0 - 1 - 2` is not a cluster graph: its endpoints are connected but not adjacent.
example : ¬ ClusterDeletion.IsClusterGraph (Graph (3, [(0, 1), (1, 2)])) := by
  intro h
  have h₁ : (Graph (3, [(0, 1), (1, 2)])).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h₂ : (Graph (3, [(0, 1), (1, 2)])).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have := h 0 2 (by decide) (h₁.reachable.trans h₂.reachable)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

-- Putting the middle vertex in the multipartite part leaves two isolated vertices.
example : PolarityTwoKTwoCFiveFreeFeasible (3, [(0, 1), (1, 2)]) := by
  refine ⟨{1}, ⟨fun x _ z _ _ hxz => ?_⟩, ?_⟩
  · exact hxz.ne (Subtype.ext ((show x.val = 1 from x.property).trans
      (show z.val = 1 from z.property).symm))
  · have noEdge : ∀ x y : ↥(({1} : Set (Fin 3))ᶜ),
        ¬ (Graph (3, [(0, 1), (1, 2)])).Adj x.val y.val := by
      intro x y
      have hx : x.val ≠ 1 := x.property
      have hy : y.val ≠ 1 := y.property
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false]
      omega
    intro u v hne hr
    obtain ⟨w⟩ := hr
    cases w with
    | nil => exact (hne rfl).elim
    | cons h _ => exact (noEdge _ _ (SimpleGraph.induce_adj.mp h)).elim

-- The endpoints of the only edge both miss vertex `2`: non-adjacency is not transitive.
example : ¬ (Graph (3, [(0, 1)])).IsCompleteMultipartite := by
  intro h
  apply @IsTrans.trans _ _ h 0 2 1 <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
