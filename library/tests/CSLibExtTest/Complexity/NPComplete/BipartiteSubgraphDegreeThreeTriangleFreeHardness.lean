/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFreeHardness

open MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec bipartiteSubgraphDegreeThreeTriangleFreeDec :=
  satDec_polyManyOneRed_bipartiteSubgraphDegreeThreeTriangleFree

example : bipartiteSubgraphDegreeThreeTriangleFreeDec [] = false := rfl

-- A single edge attains the upper bound K = |E|.
example : bipartiteSubgraphDegreeThreeTriangleFreeDec
    (bitEncode ((2, [(0, 1)], 1) : BipartiteSubgraphDegreeThreeTriangleFreeInstance)) = true := by
  classical
  simp only [bipartiteSubgraphDegreeThreeTriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, SimpleGraph.cliqueFree_of_card_lt (by simp), by decide, by decide⟩,
    ⟨_, List.Sublist.refl _, le_rfl, ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩⟩⟩
  intro v
  have h := SimpleGraph.degree_lt_card_verts (G := Graph (2, [(0, 1)], 1)) v
  simp only [Fintype.card_fin] at h
  exact h.le.trans (by decide)

-- A reversed duplicate is invalid even though the underlying graph is bipartite.
example : bipartiteSubgraphDegreeThreeTriangleFreeDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : BipartiteSubgraphDegreeThreeTriangleFreeInstance)) =
      false := by
  simp only [bipartiteSubgraphDegreeThreeTriangleFreeDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact (hw.1.2 (0, 1) (by simp)).2.2.2 (by simp)

-- A triangle cannot be used even if only one of its edges is requested.
example : ¬ WellFormed (3, [(0, 1), (1, 2), (2, 0)], 1) := by
  intro hw
  apply hw.2.2.1 {0, 1, 2}
  rw [SimpleGraph.is3Clique_triple_iff, Graph, Cslib.Complexity.Karp.edgeGraph]
  simp only [SimpleGraph.fromRel_adj]
  decide
