/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesHardness

/-! # Tests for SAT to MINIMUM SPANNING TREE DELETING K EDGES -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest)

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec minimumSpanningTreeDeletingKEdgesDec :=
  satDec_polyManyOneRed_minimumSpanningTreeDeletingKEdges

-- Two old edges of weight one become zero-weight edges, and all three spokes stay heavy.
example : liftBits (delimit [false] ++ bitEncode
      ((3, [(0, 1, 1), (1, 2, 1)], 2, 1) : MinimumKCut.MinimumKCutInstance)) =
    bitEncode ((4, [(0, 1, 0), (1, 2, 0), (0, 3, 1), (1, 3, 1), (2, 3, 1)], 1, 2) :
      MinimumSpanningTreeDeletingKEdgesInstance) := by
  have h := liftBits_encode [false] 3 [(0, 1), (1, 2)] 2 1 (by decide)
  rw [ite_eq_left (by decide), show lifted 3 [(0, 1), (1, 2)] 2 1 =
    (4, [(0, 1, 0), (1, 2, 0), (0, 3, 1), (1, 3, 1), (2, 3, 1)], 1, 2) by decide] at h
  exact h

-- With two isolated old vertices, the star alone is a minimum tree of weight two.
example : minimumSpanningTreeDeletingKEdgesDec (liftBits (delimit [] ++ bitEncode
    ((2, MinimumKCut.unitEdges [], 2, 0) : MinimumKCut.MinimumKCutInstance))) = true := by
  classical
  have h := lift_correct [] (n := 2) (es := []) (k := 2) (b := 0)
    (by simp) (by simp) (by simp) (by decide)
  rw [← h, MinimumKCut.minimumKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨(unit_wellFormed (by simp) (by simp)).2 (by decide),
    id, fun _ hv => hv, fun c hc => ⟨c, hc, rfl⟩, by decide⟩

-- An incomplete adjacency matrix is rejected even for the empty clique.
example : reduceMST (encodeKG 0 2 []) = [] := by
  rw [reduceMST, cliqueToDensest, decodeKG_encodeKG]
  decide

-- The fixed negative CLIQUE input still rejects after the last reduction.
example : minimumSpanningTreeDeletingKEdgesDec (reduceMST noKG) = false := by
  rw [← reduceMST_correct, cliqueDec_noKG]

end MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
