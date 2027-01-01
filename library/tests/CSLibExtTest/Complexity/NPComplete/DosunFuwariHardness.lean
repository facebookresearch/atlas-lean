/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DosunFuwariHardness
import CSLibExt.Complexity.NPComplete.DosunFuwariMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to DOSUN-FUWARI

The grid of a graph with one edge is a yes-instance, and the grid of a graph with a loop is a
no-instance. NP-completeness follows from the reduction and membership in NP.
-/

namespace CSLibExtTest.Complexity.NPComplete.DosunFuwariHardness

open Cslib.Complexity
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DosunFuwari

example : PolyManyOneRed Cslib.CookLevin.satDec dosunFuwariDec :=
  satDec_polyManyOneRed_dosunFuwari

example : NPComplete dosunFuwariDec :=
  NPComplete.mk dosunFuwari_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_dosunFuwari)

-- One edge between two vertices: two rows on top, three bands of seven rows, and six tiles of
-- seven columns followed by two more columns.
example : rows (board 2 [(0, 1)]) = 23 ∧ cols (board 2 [(0, 1)]) = 44 := by
  rw [board, rows_draw, cols_draw (by decide)]
  decide

private theorem dec_iff (i : DosunFuwariInstance) :
    dosunFuwariDec (bitEncode i) = true ↔ WellFormed i ∧ DosunFuwariFeasible i := by
  simp only [dosunFuwariDec, bitDecode_bitEncode, decide_eq_true_eq]

example : dosunFuwariDec (bitEncode (board 2 [(0, 1)])) = true :=
  (dec_iff _).mpr ((board_iff (by decide)).mpr
    ⟨fun v => if v = 0 then 0 else 1, by simp [Karp.ColProper]⟩)

example : dosunFuwariDec (bitEncode (board 1 [(0, 0)])) = false :=
  Bool.eq_false_iff.mpr fun h => ((board_iff (by decide)).mp ((dec_iff _).mp h)).elim
    fun _ hc => hc (0, 0) (by simp) rfl

end CSLibExtTest.Complexity.NPComplete.DosunFuwariHardness
