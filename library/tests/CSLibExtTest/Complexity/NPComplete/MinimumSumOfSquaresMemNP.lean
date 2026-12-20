/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop

example : minimumSumOfSquaresDec ∈ Cslib.Complexity.NP := minimumSumOfSquares_mem_NP

-- Three parts, with an empty middle part, and a tight budget.
example : verify (bitEncode (([1, 2, 4], 3, 25) : MinimumSumOfSquaresInstance),
    bitEncode ([0, 0, 2] : List ℕ)) = true := by
  rw [verify_iff (bitDecode_bitEncode (([1, 2, 4], 3, 25) : MinimumSumOfSquaresInstance))]
  refine ⟨by unfold WellFormed; decide, ?_⟩
  unfold sumOfSquares
  decide

-- An out-of-range label and a missing label both designate part zero.
example : verify (bitEncode (([3, 1], 2, 10) : MinimumSumOfSquaresInstance),
    bitEncode ([2] : List ℕ)) = false := by
  rw [Bool.eq_false_iff, ne_eq,
    verify_iff (bitDecode_bitEncode (([3, 1], 2, 10) : MinimumSumOfSquaresInstance))]
  rintro ⟨h, hc⟩
  have hbad : ¬ sumOfSquares [3, 1] (partition (K := 2) (by decide)
      (bitEncode ([2] : List ℕ)) 2) ≤ 10 := by
    unfold sumOfSquares
    decide
  exact hbad hc

-- The growth guard freezes before adding the first square (9 > 8).
example : addPart (totalState (delimit (encodeNat 1) ++
    (delimit (bitEncode ([3] : List ℕ)) ++ [])) 0 8) =
    totalState (delimit (encodeNat 1) ++ (delimit (bitEncode ([3] : List ℕ)) ++ [])) 0 8 := by
  simp only [addPart, totalState, square, firstFrame_delimit, afterFrame_delimit,
    readMass_eq (bitDecode_bitEncode ([3] : List ℕ)), decode_encodeNat]
  decide

-- A truncated first frame and a part count above the number of items are rejected.
example : verify ([true], []) = false := by decide

example : shape (bitEncode ([1] : List ℕ)) (encodeNat 2) (encodeNat 1) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares
