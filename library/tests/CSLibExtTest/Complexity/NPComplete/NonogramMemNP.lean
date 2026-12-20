/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.NonogramMemNP

/-!
# Tests of the NONOGRAM verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.NonogramMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Nonogram

example : nonogramDec ∈ Cslib.Complexity.NP := nonogram_mem_NP

-- The first column of a two-cell row is black and the second white.
private def puzzle : NonogramInstance := ([[1]], [[1], []])

example : verify (bitEncode puzzle, bitEncode (certificate 2 [[true, false]])) = true := by
  apply (verify_iff (bitDecode_bitEncode puzzle) (bitDecode_bitEncode
    (certificate 2 [[true, false]]))).mpr
  decide

-- Both sets of clues match separately, but the column bits do not agree with the row.
example : verify (bitEncode puzzle, bitEncode
    ((2, [0, 1], [[false, true]], [[true], [false]]) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Reversing the addresses would make that inconsistent certificate pass the cell check.
example : verify (bitEncode puzzle, bitEncode
    ((2, [1, 0], [[false, true]], [[true], [false]]) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (([[]], []) : NonogramInstance), bitEncode (certificate 0 [[]])) =
    true := by
  apply (verify_iff (bitDecode_bitEncode (([[]], []) : NonogramInstance))
    (bitDecode_bitEncode (certificate 0 [[]]))).mpr
  decide

-- A noncanonical representation of 2 in the row clue still denotes a run of length two.
example : verify (delimit (delimit (delimit [false])) ++ bitEncode ([[1], [1]] : List (List ℕ)),
    bitEncode (certificate 2 [[true, true]])) = true := by
  have h : bitDecode (α := NonogramInstance)
      (delimit (delimit (delimit [false])) ++ bitEncode ([[1], [1]] : List (List ℕ))) =
      some ([[2]], [[1], [1]]) := rfl
  apply (verify_iff h (bitDecode_bitEncode (certificate 2 [[true, true]]))).mpr
  decide

example : verify ([], bitEncode (certificate 0 [])) = false := by decide

example : verify (bitEncode puzzle, []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.NonogramMemNP
