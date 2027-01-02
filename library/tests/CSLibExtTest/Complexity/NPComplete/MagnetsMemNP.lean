/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MagnetsMemNP

/-! # Tests for the MAGNETS verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MagnetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Magnets

example : magnetsDec ∈ Cslib.Complexity.NP := magnets_mem_NP

-- One horizontal domino, with column clues fixing its orientation.
private def puzzle : MagnetsInstance := (2, 1, [((0, 0), (0, 1))], [(1, 1)], [(1, 0), (0, 1)])

private def solution (a : Cell puzzle) : SignType := if a.2.val = 0 then 1 else -1

private theorem check_solution : check (puzzle, table solution) = true := by decide

example : magnetsDec (bitEncode puzzle) = true := by
  classical
  simp only [magnetsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ((check_iff _ _).1 check_solution).imp_right fun h => ⟨_, h⟩

-- A blank domino does not meet the row clue.
example : check (puzzle, table (i := puzzle) fun _ => 0) = false := by decide

-- Repeating a domino violates exact coverage even if both copies join neighbours.
example (T : List (List ℕ)) : check ((2, 1, [((0, 0), (0, 1)), ((0, 0), (0, 1))],
    [(0, 0)], [(0, 0), (0, 0)]), T) = false := rfl

-- No cells, and no required poles in either column.
example : magnetsDec (bitEncode ((2, 0, [], [], [(0, 0), (0, 0)]) : MagnetsInstance)) = true := by
  classical
  simp only [magnetsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨rfl, rfl, by simp, .refl _⟩, fun _ => 0, ?_⟩
  simp

-- The bit string `1` encodes no instance.
example : magnetsDec [true] = false := by
  have h : bitDecode (α := MagnetsInstance) [true] = none := rfl
  simp [magnetsDec, h]

end CSLibExtTest.Complexity.NPComplete.MagnetsMemNP
