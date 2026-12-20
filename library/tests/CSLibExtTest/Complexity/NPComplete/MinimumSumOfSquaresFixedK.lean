/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

example : minimumSumOfSquaresFixedKDec 2 ∈ Cslib.Complexity.NP :=
  minimumSumOfSquaresFixedK_mem_NP 2 le_rfl

-- With two parts the certificate [0, 1] attains the bound exactly.
example : verify (K := 2) (by decide)
    (bitEncode (([2, 3], 13) : List ℕ × ℕ), bitEncode ([0, 1] : List ℕ)) = true := by
  rw [verify_iff _ (bitDecode_bitEncode (([2, 3], 13) : List ℕ × ℕ))]
  unfold WellFormed MinimumSumOfSquares.WellFormed withK MinimumSumOfSquares.sumOfSquares
  decide

-- Missing labels cannot hide an item: both sizes go to part zero.
example : verify (K := 2) (by decide) (bitEncode (([2, 3], 13) : List ℕ × ℕ), []) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff _ (bitDecode_bitEncode (([2, 3], 13) : List ℕ × ℕ))]
  unfold WellFormed MinimumSumOfSquares.WellFormed withK MinimumSumOfSquares.sumOfSquares
  decide

-- A truncated input is rejected before comparing costs.
example : verify (K := 2) (by decide) ([true], []) = false := by decide

-- The shifted addend grows through a run of zero bits.
example : firstFrame (shiftAdd^[4] (registers 9 9 9)) = Computability.encodeNat 81 := by
  decide

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK
