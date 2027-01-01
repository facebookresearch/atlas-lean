/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-! # Tests for the reduction to MINIMUM MAX-FLOW SPANNING TREE -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree

open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumMaxFlowSpanningTreeDec :=
  satDec_polyManyOneRed_minimumMaxFlowSpanningTree

-- The empty source graph still produces a root and four pendant vertices.
example : convertGraph (encodeE 0 []) = BitstringEncoding.bitEncode
    ((5, [(1, 0), (2, 0), (3, 0), (4, 0)], 6) :
      ShortestTotalPathLengthSpanningTree.ShortestTotalPathLengthSpanningTreeInstance) := by
  rfl

-- Repeated or reversed edges do not invalidate the output.
example : minimumMaxFlowSpanningTreeDec (convertGraph (encodeE 2 [(0, 1), (1, 0), (0, 1)])) =
    true := by
  have valid : ∀ e ∈ ([(0, 1), (1, 0), (0, 1)] : List (ℕ × ℕ)),
      e.1 < 2 ∧ e.2 < 2 ∧ e.1 ≠ e.2 := by decide
  rw [← convert_correct _ valid, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper valid]
  refine ⟨fun e h => ⟨(valid e h).1, (valid e h).2.1⟩, fun v => if v = 0 then 0 else 1, ?_⟩
  unfold ColProper
  decide

-- The 3-COLOR fallback for malformed SAT inputs is a four-clique.
example : minimumMaxFlowSpanningTreeDec (convertGraph (reduceCol [true])) = false := by
  rw [show reduceCol [true] = noCol from rfl, noCol, ← convert_correct _ (by decide)]
  exact col3Dec_noCol

end MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
