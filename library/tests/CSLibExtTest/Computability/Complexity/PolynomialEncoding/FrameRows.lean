/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows

/-!
# Tests for rows of frames

The tests evaluate the two-entry row test on rows of the right shape and values, of the wrong
shape and of the wrong values, and the frame-multiplicity check on encoded lists with and without
a repeated entry, and apply the lemmas that read both on decoded lists and the covering-list lemma.
-/

open Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.PolynomialEncoding.FrameRows

set_option maxRecDepth 20000

-- Two-entry rows.
example : twoEntriesRaw (bitEncode (3 : ℕ)) (bitEncode (5 : ℕ))
    (bitEncode ([3, 5] : List ℕ)) = true := by decide
example : twoEntriesRaw (bitEncode (3 : ℕ)) (bitEncode (5 : ℕ))
    (bitEncode ([5, 3] : List ℕ)) = false := by decide
example : twoEntriesRaw (bitEncode (3 : ℕ)) (bitEncode (5 : ℕ))
    (bitEncode ([3, 5, 0] : List ℕ)) = false := by decide
example : twoEntriesRaw (bitEncode (0 : ℕ)) (bitEncode (0 : ℕ))
    (bitEncode ([0] : List ℕ)) = false := by decide
example : twoEntriesRaw (bitEncode (2 : ℕ)) (bitEncode (9 : ℕ))
    (bitEncode ([2, 9] : List ℕ)) = decide (([2, 9] : List ℕ) = [2, 9]) :=
  twoEntriesRaw_eq (bitDecode_bitEncode _)

-- Distinct entries of encoded lists.
example : countCheck false (bitEncode ([[0, 1], [1, 0]] : List (List ℕ))) [true, true] = true :=
  by decide
example : countCheck false (bitEncode ([[0, 1], [1, 0], [0, 1]] : List (List ℕ))) [true, true] =
    false := by decide
example : countCheck false (bitEncode ([[0, 1], [1, 0]] : List (List ℕ))) [true, true] =
    decide ([[0, 1], [1, 0]] : List (List ℕ)).Nodup :=
  countCheck_bitEncode _

-- A covering list.
example : (1 : ℕ) ∈ ([2, 0, 1] : List ℕ) :=
  mem_of_nodup_of_lt_of_length_le (M := 3) (by decide) (by decide) (by decide) (by decide)
