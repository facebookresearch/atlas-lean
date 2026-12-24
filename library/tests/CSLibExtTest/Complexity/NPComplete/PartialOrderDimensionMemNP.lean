/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartialOrderDimensionMemNP

/-!
# PARTIAL ORDER DIMENSION NP membership tests

The verifier of `CSLibExt.Complexity.NPComplete.PartialOrderDimensionMemNP` reads an encoded
certificate as the check on the decoded instance, which kernel evaluation then decides. It accepts
the order on three vertices whose top vertex lies above two incomparable vertices, with the bound
`K = 2` and the two orderings that swap the bottom vertices, and the chain on three vertices with
`K = 1`. It rejects, for the first order with `K = 1`, the certificate that gives both bottom
vertices the same position, and also a certificate whose indices repeat, a bound `K` above the
number of matrix entries, and a certificate bit string that does not decode. Soundness then turns
the accepted certificate of the first order into its acceptance by the decision problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

-- The vertices `0` and `1` lie below `2` and are incomparable; the bound is `K`.
private abbrev peak (K : ℕ) : PartialOrderDimensionInstance :=
  ([[false, false, true], [false, false, true], [false, false, false]], K)

-- The orderings `0 < 1 < 2` and `1 < 0 < 2`, as positions.
private abbrev peakRealizer : ℕ × List (ℕ × List ℕ) :=
  (3, [(0, [0, 1]), (1, [1, 0]), (2, [2, 2])])

example : verify (bitEncode (peak 2), bitEncode peakRealizer) = true := by
  rw [verify_encode (bitDecode_bitEncode _)]
  decide +kernel

-- One ordering with both bottom vertices at position `0`.
example : verify (bitEncode (peak 1),
    bitEncode ((3, [(0, [0]), (1, [0]), (2, [1])]) : ℕ × List (ℕ × List ℕ))) = false := by
  rw [verify_encode (bitDecode_bitEncode _)]
  decide +kernel

-- The second entry repeats the index `0`.
example : verify (bitEncode (peak 2),
    bitEncode ((3, [(0, [0, 1]), (0, [1, 0]), (2, [2, 2])]) : ℕ × List (ℕ × List ℕ))) =
      false := by
  rw [verify_encode (bitDecode_bitEncode _)]
  decide +kernel

-- The chain `0 < 1 < 2` and its single ordering.
example : verify (bitEncode
    (([[false, true, true], [false, false, true], [false, false, false]], 1) :
      PartialOrderDimensionInstance),
    bitEncode ((3, [(0, [0]), (1, [1]), (2, [2])]) : ℕ × List (ℕ × List ℕ))) = true := by
  rw [verify_encode (bitDecode_bitEncode _)]
  decide +kernel

-- One vertex allows `K ≤ 1` only.
example : verify (bitEncode (([[false]], 2) : PartialOrderDimensionInstance),
    bitEncode ((1, [(0, [0])]) : ℕ × List (ℕ × List ℕ))) = false := by
  rw [verify_encode (bitDecode_bitEncode _)]
  decide +kernel

-- A lone continuation bit decodes as no certificate.
example : verify (bitEncode (peak 2), [true]) = false := by
  decide +kernel

-- The accepted certificate shows that the first order has dimension at most `2`.
example : partialOrderDimensionDec (bitEncode (peak 2)) = true := by
  have h := check_sound (i := peak 2) (c := peakRealizer) (by decide +kernel)
  simp [partialOrderDimensionDec, bitDecode_bitEncode, h]

end CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionMemNP
