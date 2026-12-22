/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesHardness

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes

open Cslib.Logic.LegacyPL
open BitstringEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

private def satisfiable : MonotoneThreeSatInstance :=
  (2, [[(1, true), (0, true), (1, true)], [(1, false), (1, false), (1, false)]])

private def contradictory : MonotoneThreeSatInstance :=
  (1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]])

-- The second test can satisfy the first clause; the next clause swaps the targets.
example : (instanceOf satisfiable).2.2.1 =
    [(1, 0, 3, 3), (1, 0, 2, 2), (1, 1, 6, 4), (1, 0, 6, 5), (1, 1, 6, 2),
      (1, 1, 7, 9), (1, 1, 8, 9), (1, 1, 2, 9), (2, 0, 0, 0)] := by decide

example : strongInequivalenceOfIanovSchemesDec (reduce (bitEncode satisfiable)) = true := by
  classical
  rw [← reduce_correct, monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨valid_iff.mp (by decide), [true, false], rfl, ?_⟩
  exact CNF.satisfies_cons.mpr ⟨⟨(0, true), by decide, rfl⟩,
    CNF.satisfies_cons.mpr ⟨⟨(1, false), by decide, rfl⟩, CNF.satisfies_nil _⟩⟩

example : strongInequivalenceOfIanovSchemesDec (reduce (bitEncode contradictory)) = false := by
  rw [← reduce_correct, monotoneThreeSatDec, bitDecode_bitEncode]
  have h : ¬ MonotoneThreeSatFeasible contradictory := by
    rintro ⟨a, _, ha⟩
    simp only [contradictory, CNF.satisfies_cons, CNF.satisfies_nil, CNFClause.satisfies_cons,
      CNFClause.satisfies_nil, CNFLiteral.satisfies_def, or_false, or_self, and_true] at ha
    exact Bool.noConfusion (ha.1.symm.trans ha.2)
  simp [h]

-- A formula with no variables or clauses is accepted.
example : strongInequivalenceOfIanovSchemesDec (reduce (bitEncode ((0, []) :
    MonotoneThreeSatInstance))) = true := by
  classical
  rw [← reduce_correct, monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨valid_iff.mp (by decide), [], rfl, CNF.satisfies_nil _⟩

-- A truncated frame, a short clause, mixed polarity, and an out-of-range variable.
example : reduce [true] = [] := by decide

example : reduce (bitEncode ((1, [[(0, true)]]) : MonotoneThreeSatInstance)) = [] := by decide

example : reduce (bitEncode ((1, [[(0, true), (0, false), (0, true)]]) :
    MonotoneThreeSatInstance)) = [] := by decide

example : reduce (bitEncode ((1, [[(1, true), (1, true), (1, true)]]) :
    MonotoneThreeSatInstance)) = [] := by decide

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes
