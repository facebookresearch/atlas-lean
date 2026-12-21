/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AllOrNothingMemNP

/-!
# All or Nothing membership tests

A square can be traversed in one loop. Splitting the square by rows gives one entry into
each region; splitting it by diagonals gives two. The latter split also fails connectivity.
-/

namespace CSLibExtTest.Complexity.NPComplete.AllOrNothingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AllOrNothing

private abbrev square : AllOrNothingInstance := (2, [[0, 0], [1, 1]])
private abbrev diagonal : AllOrNothingInstance := (2, [[0, 1], [1, 0]])
private abbrev loopCells : List Point := [(0, 0), (0, 1), (1, 1), (1, 0), (0, 0)]
private abbrev indices := [0, 1, 2, 3, 4, 5]

example : allOrNothingDec (bitEncode square) = true := by
  simp only [allOrNothingDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply check_sound (w := 2) (U := indices) (D := [[0, 1], [0, 1]]) (p := loopCells)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold shape; decide
  · unfold covers; decide
  · unfold connectedCheck someCell eachCell every lookup near; decide
  · unfold cycleCheck every pt near; decide
  · unfold regionCheck eachCell every visited lookup near; decide
  · unfold entryCheck every enters pt lookup; decide

example : ¬ entryCheck diagonal indices loopCells := by
  intro h
  have := h 0 (by decide) (by decide) 1 (by decide) (by decide) 3 (by decide) (by decide)
    (by unfold enters lookup pt; decide) (by unfold enters lookup pt; decide)
  contradiction

example : ¬ connectedCheck diagonal 2 indices [[0, 0], [0, 0]] := by
  unfold connectedCheck someCell eachCell every lookup near
  decide

-- No three-edge cycle fits inside a single cell.
example : allOrNothingDec (bitEncode ((1, [[0]]) : AllOrNothingInstance)) = false := by
  simp only [allOrNothingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, u, c, hc, -⟩
  have hl := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  have hu := hc.length_le_natCard
  simp [rows, cols] at hu
  exact (by decide : ¬ (3 : ℕ) ≤ 1) (hl.trans hu)

example : allOrNothingDec [true] = false := rfl

example : allOrNothingDec ∈ Cslib.Complexity.NP := allOrNothing_mem_NP

end CSLibExtTest.Complexity.NPComplete.AllOrNothingMemNP
