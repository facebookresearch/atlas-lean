/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to MINIMUM ERROR CORRECTION
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumErrorCorrection

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Holes, including the implicit ones past the end of a row, cost nothing.
example : mismatches [1, 2, 0] (fun _ : Fin 4 => true) = 1 := by decide

-- The three columns around one triangle, with the first row on a side of its own.
example : minimumErrorCorrectionDec (bitEncode
    ((3, [[0, 2, 1], [1, 0, 2], [2, 1, 0]], 1) : MinimumErrorCorrectionInstance)) = true := by
  rw [minimumErrorCorrectionDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun i => decide (i.val = 2), fun i => decide (i.val = 0),
    fun r => decide (r.val ≠ 0), ?_⟩
  decide

-- A wrong width or an entry outside the alphabet is rejected regardless of the budget.
example : minimumErrorCorrectionDec (bitEncode
    ((2, [[1]], 5) : MinimumErrorCorrectionInstance)) = false := by
  simp [minimumErrorCorrectionDec, WellFormed]

example : minimumErrorCorrectionDec (bitEncode
    ((1, [[3]], 5) : MinimumErrorCorrectionInstance)) = false := by
  simp [minimumErrorCorrectionDec, WellFormed]

example : minimumErrorCorrectionDec [] = false := rfl

-- One and the same map handles the empty conjunction, an empty clause, and a decoding failure.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumErrorCorrectionDec (f (encodeCNF [])) = true ∧
    minimumErrorCorrectionDec (f (encodeCNF [[]])) = false ∧
    minimumErrorCorrectionDec (f []) = false := by
  obtain ⟨f, ht, h⟩ := satDec_polyManyOneRed_minimumErrorCorrection
  refine ⟨f, ht, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.MinimumErrorCorrection
