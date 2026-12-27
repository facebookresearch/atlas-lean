/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameChains

/-! # Marks of frames and lists of Booleans: examples -/

public section

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameChains

-- Two of the three entries of `[true, false, true]` are `true`, so there are two marks.
example : trueMarks (bitEncode [true, false, true]) = [false, false] := by
  rw [trueMarks_of_bitDecode_bools (bitDecode_bitEncode _)]
  rfl

-- Of the payloads `[true]`, `[false, false]` and `[]`, only the first ends in `true`.
example : trueMarks ([[true], [false, false], []].map delimit).flatten = [false] := by
  rw [trueMarks_flatten_delimit]
  rfl

-- The marks of `[true, true, false]` are more than `1` and exactly `2`.
example : frameLt (bitEncode (1 : ℕ)) (trueMarks (bitEncode [true, true, false])) = true := by
  rw [trueMarks_of_bitDecode_bools (bitDecode_bitEncode _), frameLt_replicate]
  decide

example :
    frameCountEq (bitEncode (2 : ℕ)) (trueMarks (bitEncode [true, true, false])) = true := by
  rw [trueMarks_of_bitDecode_bools (bitDecode_bitEncode _), frameCountEq_replicate]
  decide

-- A raw list of Booleans is the list of its one-bit frames.
example : bitEncode [false, true] = delimit [false] ++ delimit [true] := by
  rw [eq_flatten_of_bitDecode_bools (bitDecode_bitEncode [false, true])]
  rfl

-- The lockstep check of two lists of numbers is their equality.
example : (decide ([1, 2].length = [1, 3].length) &&
    ([1, 2].zip [1, 3]).all fun q : ℕ × ℕ => q.1 == q.2) = false := by
  rw [decide_length_eq_and_all_zip_beq]
  decide

-- A list zipped with its doubles: every entry is at most its double.
example : (([1, 2, 3].zip ([1, 2, 3].map (2 * ·))).all fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) =
    true := by
  rw [all_zip_map_self [1, 2, 3] (2 * ·) fun a b => decide (a ≤ b)]
  decide

end
