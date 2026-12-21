/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-! # Tests for the SAT reduction to CONNECTED BIPARTITE SUBGRAPH -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec connectedBipartiteSubgraphDec :=
  satDec_polyManyOneRed_connectedBipartiteSubgraph

-- An undirected edge cannot be counted twice by reversing its orientation.
example : connectedBipartiteSubgraphDec
    (bitEncode ((2, [(0, 1), (1, 0)], 2) : ConnectedBipartiteSubgraphInstance)) = false := by
  simp [connectedBipartiteSubgraphDec, bitDecode_bitEncode, WellFormed]

-- A single crossing edge suffices when it spans all vertices.
example : ConnectedBipartiteSubgraphFeasible (2, [(0, 1)], 1) := by
  refine ⟨[(0, 1)], List.Sublist.refl _, le_rfl, ?_, ⟨SimpleGraph.Coloring.mk id ?_⟩⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0, fun i => ?_⟩
    have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases h i with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp)⟩
  · exact fun h => h.1

-- Keeping the same edge while adding an isolated vertex breaks connectivity.
example : ¬ ConnectedBipartiteSubgraphFeasible (3, [(0, 1)], 1) := by
  rintro ⟨es, hs, -, hc, -⟩
  change (Cslib.Complexity.Karp.edgeGraph 3 es).Connected at hc
  obtain ⟨v, hv⟩ := hc.preconnected.exists_adj_of_nontrivial 2
  rcases hv.2 with h | h <;> have := hs.subset h <;> simp at this

end MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
