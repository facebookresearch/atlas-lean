/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TilepaintHardness

/-!
# Tests for the reduction to TILEPAINT
-/

namespace CSLibExtTest.Complexity.NPComplete.TilepaintHardness

open MetaMathlibExt.Complexity.NPComplete.Tilepaint

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec tilepaintDec :=
  satDec_polyManyOneRed_tilepaint

-- One edge gives a grid of six rows and 36 columns that can be painted.
example : WellFormed (Graph.ofEdges 2 [(0, 1)]).inst ∧
    TilepaintFeasible (Graph.ofEdges 2 [(0, 1)]).inst :=
  ⟨Graph.wellFormed (by decide), (Graph.feasible_ofEdges (by decide) (by decide)).mpr
    ⟨fun v => if v = 0 then 0 else 1, by unfold Cslib.Complexity.Karp.ColProper; decide⟩⟩

-- The tiles of the two ends (blocks 0 and 3) and of the edge (block 6) are two cells wide in the
-- row of the edge and one cell wide in the row without an edge. Padding blocks have no wide tile.
example : let G := Graph.ofEdges 2 [(0, 1)]
    (List.range 21).map (G.name 0) =
      [0, 0, 3, 4, 7, 7, 8, 11, 11, 12, 12, 15, 16, 19, 19, 20, 23, 23, 24, 24, 27] ∧
    (List.range 21).map (G.name 3) =
      [1, 3, 3, 5, 7, 7, 9, 11, 11, 13, 15, 15, 17, 19, 19, 21, 23, 23, 25, 27, 27] ∧
    (List.range 6).map G.rowSum = [5, 4, 5, 4, 5, 4] ∧
    (List.range 9).map G.colSum = [2, 1, 0, 2, 0, 0, 2, 0, 0] := by decide

-- The complete graph on four vertices has no proper coloring, and its grid cannot be painted.
example : ¬TilepaintFeasible
    (Graph.ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).inst := by
  rw [Graph.feasible_ofEdges (by decide) (by decide)]
  rintro ⟨f, hf⟩
  simp only [Cslib.Complexity.Karp.ColProper, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true] at hf
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d at hf
  revert a b c d
  decide

-- The bit string `1101011` holds the numbers 2 and 1 and an incomplete third number, so it has
-- no complete edge.
example : (readGraph [true, true, false, true, false, true, true]).edge 0 = false := by decide

end CSLibExtTest.Complexity.NPComplete.TilepaintHardness
