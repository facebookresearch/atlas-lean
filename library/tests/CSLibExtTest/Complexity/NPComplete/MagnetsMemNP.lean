/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MagnetsMemNP
import Mathlib.Data.Fintype.Prod

/-! # Tests for the MAGNETS verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MagnetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Magnets

example : magnetsDec ∈ Cslib.Complexity.NP := magnets_mem_NP

-- One horizontal domino, with column clues fixing its orientation.
private def puzzle : MagnetsInstance := (2, 1, [((0, 0), (0, 1))], [(1, 1)], [(1, 0), (0, 1)])

private def solution (a : Cell puzzle) : SignType := if a.2.val = 0 then 1 else -1

example : verify (bitEncode puzzle, cert solution) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    check_iff (bitDecode_bitEncode puzzle), cert_axes, true_and, cert_assignment]
  constructor
  · refine ⟨rfl, rfl, ?_, .refl _⟩
    simp only [puzzle, List.forall_mem_singleton]
    exact ⟨(0, 0), (0, 1), rfl, rfl, by simp [Grid, SimpleGraph.pathGraph_adj]⟩
  · simp only [Solves, MetaMathlibExt.Complexity.NPComplete.Magnets.Balanced,
      Compatible, Counts, puzzle, List.forall_mem_singleton, Prod.forall,
      Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    decide

-- A blank domino does not meet the row clue.
example : check (bitEncode puzzle) (cert (i := puzzle) (fun _ => 0)) = false := by
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode puzzle), cert_assignment]
  rintro ⟨-, -, -, -, hrow, -⟩
  have h := (hrow ⟨0, by decide⟩).1
  exact absurd h (by decide)

-- Repeating a domino violates exact coverage even if both copies join neighbours.
example (w : List Bool) : check (bitEncode ((2, 1, [((0, 0), (0, 1)), ((0, 0), (0, 1))],
    [(0, 0)], [(0, 0), (0, 0)]) : MagnetsInstance)) w = false := by
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode _)]
  rintro ⟨-, h, -⟩
  have he := h.2.2.2.length_eq
  exact absurd he (by decide)

-- No cells, and no required poles in either column.
example : magnetsDec (bitEncode ((2, 0, [], [], [(0, 0), (0, 0)]) : MagnetsInstance)) = true := by
  classical
  simp only [magnetsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨rfl, rfl, by simp, .refl _⟩, fun _ => 0, ?_⟩
  simp

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := MagnetsInstance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.MagnetsMemNP
