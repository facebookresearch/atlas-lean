/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KingdominoMemNP
import Mathlib.Order.SuccPred.Int

/-! Regression tests for the KINGDOMINO certificate verifier. -/

namespace CSLibExtTest.Complexity.NPComplete.KingdominoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Kingdomino

private def tile : Domino := ((7, 1), (7, 0))

-- For one domino the shift is 2, so the positions are (1, 0) and (2, 0).
private def placed : Trace :=
  ([(1, (3, 2), (4, 2))], [[], [((3, 2), tile.1), ((4, 2), tile.2)]])

private theorem placeable : can 2 [] tile (3, 2) (4, 2) := by
  simp [can, CanPlace, Touches, pos, tower, boardGraph, SimpleGraph.boxProd_adj,
    SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq]

-- The first cell carries the only crown. Both cells reach it; the second uses the
-- rank-zero diagonal pair as its parent. No zero-valued pairs are needed.
private def witness : Cert :=
  (List.range 5, placed, [((0, 0), 0), ((1, 0), 1)], [1, 1])

example : check ([tile], 2) witness := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ⟨?_, by decide, rfl, ?_⟩, by decide⟩
  · exact fun k hk => List.mem_range.mpr (Nat.lt_succ_of_le hk)
  · intro k _ hk
    obtain rfl : k = 0 := by simpa using hk
    refine ⟨⟨fun h => (one_ne_zero h).elim, fun _ => placeable⟩, advance_iff.mpr ⟨?_, rfl⟩⟩
    intro j hj
    change j ≤ 0 at hj
    exact List.mem_range.mpr (by omega)
  · change ranked 2 [((1, 0), tile.1), ((2, 0), tile.2)] [((0, 0), 0), ((1, 0), 1)]
    simp [ranked, edge, tile, boardGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
      Order.covBy_iff_add_one_eq]
  · intro k hk
    change k ≤ 2 at hk
    exact List.mem_range.mpr (by omega)

example : ¬ check ([tile], 3) witness := fun h => (by decide : ¬ 3 ≤ 2) h.2.2

-- Omitting the last coordinate from the search domain invalidates the certificate.
example : ¬ check ([tile], 2) (List.range 4, witness.2) := by
  intro h
  exact (by decide : 4 ∉ List.range 4) (h.1.2.2.1 4 (by decide))

-- Counting the diagonal twice would also sum to 2. Different ranks do not make
-- these two claims distinct scoring pairs.
example : ¬ check ([tile], 2) (List.range 5, placed, [((0, 0), 0), ((0, 0), 1)], [1, 1]) := by
  intro h
  exact (by decide : ¬ ([(0, 0), (0, 0)] : List Pair).Nodup) h.2.1.2.1

-- The empty board would meet a zero threshold, but the first domino cannot be lost.
example : ¬ check ([tile], 0) (List.range 5, ([default], [[], []]), [], []) := by
  intro h
  have hl := (h.1.2.2.2 0 (by decide) (by decide)).1
  exact hl.1 rfl 3 (by decide) 2 (by decide) 4 (by decide) 2 (by decide) placeable

-- A truncated first frame cannot decode as a certificate.
example : bitDecode (α := Cert) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.KingdominoMemNP
