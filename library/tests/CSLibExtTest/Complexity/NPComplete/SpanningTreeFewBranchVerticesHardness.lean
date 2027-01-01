/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesHardness

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec spanningTreeFewBranchVerticesDec :=
  satDec_polyManyOneRed_spanningTreeFewBranchVertices

-- The empty graph passes the edge-list checks but has no spanning tree.
example : WellFormed (0, [], 0) ∧
    spanningTreeFewBranchVerticesDec
      (bitEncode ((0, [], 0) : SpanningTreeFewBranchVerticesInstance)) = false := by
  refine ⟨by simp [WellFormed], ?_⟩
  have h : ¬ SpanningTreeFewBranchVerticesFeasible (0, [], 0) := by
    rintro ⟨T, -, ht, -⟩
    exact (Nat.lt_irrefl 0) (Fin.pos_iff_nonempty.mpr ht.connected.nonempty)
  simp [spanningTreeFewBranchVerticesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
