/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DiameterSpanningSubgraphMemNP

/-! # Tests of the DIAMETER SPANNING SUBGRAPH certificate -/

namespace CSLibExtTest.Complexity.NPComplete.DiameterSpanningSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph

private def zeroEdge : DiameterSpanningSubgraphInstance := (2, [(0, 1, 2, 0)], 2, 1)

private def rows : List Row := [((0, 1, 2, 0), 1, 2, 0)]

private def table : List Entry := [(0, 0, 0, 0), (1, 1, 0, 0), (0, 1, 1, 0), (1, 0, 1, 0)]

-- A zero-length edge can be used in both directions, at exactly the budget.
private theorem zero_check : Check zeroEdge (rows, [0, 1], table) := by
  unfold Check Rows Link VertexList Routes Joins ends
  decide

-- The same table with no hop decrease on the way to 1 is rejected.
example : ¬ Routes rows [0, 1] [(0, 0, 0, 0), (1, 1, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0)] 1 := by
  unfold Routes Joins ends
  decide

-- A certificate cannot spend more than the budget or omit a vertex of the instance.
example : ¬ Rows (2, [(0, 1, 2, 0)], 1, 1) rows := by
  unfold Rows Link ends
  decide

example : ¬ VertexList 3 [0, 2] := by
  unfold VertexList
  decide

example : Check (0, [], 1, 1) ([], [], []) := by
  unfold Check Rows Link VertexList Routes Joins ends
  decide

-- The verifier provided by the theorem admits a short witness and rejects a truncated input.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode zeroEdge).length ∧ v (bitEncode zeroEdge, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) = false) := by
  obtain ⟨p, v, hv, h⟩ := diameterSpanningSubgraph_mem_NP
  refine ⟨p, v, hv, (h _).mp ?_, fun w hw => Bool.eq_false_iff.mpr fun ha => ?_⟩
  · simpa [diameterSpanningSubgraphDec] using check_sound zero_check
  · have hn : diameterSpanningSubgraphDec [true] = false := rfl
    exact Bool.eq_false_iff.mp hn ((h [true]).mpr ⟨w, hw, ha⟩)

end CSLibExtTest.Complexity.NPComplete.DiameterSpanningSubgraphMemNP
