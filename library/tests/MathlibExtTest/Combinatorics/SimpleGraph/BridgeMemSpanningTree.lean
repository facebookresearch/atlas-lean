/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BridgeMemSpanningTree

/-! # Tests for bridges and spanning trees -/

open SimpleGraph MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

-- The statement, applied to an arbitrary connected graph on a finite type.
example {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hb : ¬ (G.deleteEdges {e}).Connected) (T : G.Subgraph)
    (hT : IsSpanningTree T) : e ∈ T.edgeSet :=
  mem_edgeSet_of_isSpanningTree_of_not_connected_deleteEdges hG he hb T hT

-- The single edge of the complete graph on two vertices is a bridge, so every spanning tree
-- contains it.
example (T : (⊤ : SimpleGraph (Fin 2)).Subgraph) (hT : IsSpanningTree T) :
    s(0, 1) ∈ T.edgeSet := by
  refine mem_edgeSet_of_isSpanningTree_of_not_connected_deleteEdges
    connected_top (by simp) ?_ T hT
  intro h
  have hb : (⊤ : SimpleGraph (Fin 2)).deleteEdges {s(0, 1)} = ⊥ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [deleteEdges_adj, Sym2.eq_swap]
  rw [hb] at h
  exact absurd (reachable_bot.mp (h.preconnected 0 1)) (by decide)
