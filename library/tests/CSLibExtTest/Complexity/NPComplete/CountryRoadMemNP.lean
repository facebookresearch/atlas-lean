/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CountryRoadMemNP

/-! # Tests for the COUNTRY ROAD certificate -/

namespace CSLibExtTest.Complexity.NPComplete.CountryRoadMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CountryRoad

example : countryRoadDec ∈ Cslib.Complexity.NP := countryRoad_mem_NP

-- An unfinished frame is not an instance.
example : countryRoadDec [true] = false := by
  have h : bitDecode (α := CountryRoadInstance) [true] = none := rfl
  simp [countryRoadDec, h]

private abbrev tour : List (ℕ × ℕ) := [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]

-- One region, with the clue four. The repeated endpoint counts only once, and there
-- is no entry from outside the region.
private abbrev square : CountryRoadInstance := ([[0, 0], [0, 0]], [5])

example : countryRoadDec (bitEncode square) = true := by
  simp only [countryRoadDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply sound (C := (tour, [[0, 1], [1, 2]]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Shape
    decide
  · intro k hk
    obtain rfl : k = 0 := by simpa [square, regionCount] using hk
    unfold Rooted SomeCell Every Next
    decide
  · unfold Loop Closed Next
    decide
  · unfold Rules Every Next
    refine ⟨by decide, fun k hk => ?_, fun k hk _ => ?_, by decide⟩ <;>
      obtain rfl : k = 0 := by simpa [square, regionCount] using hk
    · simp [tour, tally, List.range_succ, atPt]
    · simp [tour, tally, List.range_succ, atPt, clue]

-- Traversing an edge twice is not a cycle, nor is traversing the square twice.
example : ¬ Loop square [(0, 0), (1, 0), (0, 0)] ∧ ¬ Loop square (tour ++ tour.tail) := by
  unfold Loop Closed Next
  decide

-- Counting the starting cell twice would incorrectly validate a clue of five.
example : ¬ Rules ([[0, 0], [0, 0]], [6]) tour := by
  intro h
  have ht := h.2.2.1 0 (by decide) (by decide)
  simp [tour, tally, List.range_succ, atPt, clue] at ht

-- The two visits to region zero are separate entries, including the closing dart.
example : ¬ Rules ([[0, 1], [1, 0]], [0, 0]) tour := by
  intro h
  have ht := h.2.1 0 (by decide)
  simp [tour, tally, List.range_succ, atPt] at ht

-- Diagonal cells of a checkerboard are not neighbours.
example : ¬ Rooted ([[0, 1], [1, 0]], [0, 0]) [[0, 0], [0, 1]] 0 := by
  unfold Rooted SomeCell Every Next
  decide

end CSLibExtTest.Complexity.NPComplete.CountryRoadMemNP
