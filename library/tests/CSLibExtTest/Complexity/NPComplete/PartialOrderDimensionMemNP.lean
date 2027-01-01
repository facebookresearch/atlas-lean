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

The decoded check accepts two orderings that realize a pair of incomparable vertices below a
third vertex with `K = 2`, and one ordering for a chain with `K = 1`. We test the position,
index and size checks separately, as well as decoding a malformed certificate. Soundness turns
the first accepted certificate into acceptance by the decision problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

example : partialOrderDimensionDec ∈ Cslib.Complexity.NP := partialOrderDimension_mem_NP

-- The vertices `0` and `1` lie below `2` and are incomparable; the bound is `K`.
private abbrev peak (K : ℕ) : PartialOrderDimensionInstance :=
  ([[false, false, true], [false, false, true], [false, false, false]], K)

-- The orderings `0 < 1 < 2` and `1 < 0 < 2`, as positions.
private abbrev peakRealizer : ℕ × List (ℕ × List ℕ) :=
  (3, [(0, [0, 1]), (1, [1, 0]), (2, [2, 2])])

example : check (peak 2) peakRealizer = true := by decide +kernel

-- One ordering with both bottom vertices at position `0`.
example : check (peak 1) (3, [(0, [0]), (1, [0]), (2, [1])]) = false := by decide +kernel

-- The second entry repeats the index `0`.
example : check (peak 2) (3, [(0, [0, 1]), (0, [1, 0]), (2, [2, 2])]) = false := by
  decide +kernel

-- Distinct indices must still occur in vertex order.
example : check (peak 2) (3, [(1, [0, 1]), (0, [1, 0]), (2, [2, 2])]) = false := by
  decide +kernel

-- The chain `0 < 1 < 2` and its single ordering.
example : check ([[false, true, true], [false, false, true], [false, false, false]], 1)
    (3, [(0, [0]), (1, [1]), (2, [2])]) = true := by
  decide +kernel

-- A zip with no entries would skip the only row; the index check rejects it.
example : check ([[false]], 1) (1, []) = false := by decide +kernel

-- One vertex allows `K ≤ 1` only.
example : check ([[false]], 2) (1, [(0, [0])]) = false := by decide +kernel

-- A lone continuation bit decodes as no certificate.
example : bitDecode (α := Certificate) [true] = none := by decide +kernel

-- The accepted certificate shows that the first order has dimension at most `2`.
example : partialOrderDimensionDec (bitEncode (peak 2)) = true := by
  have h := check_sound (i := peak 2) (c := peakRealizer) (by decide +kernel)
  simp [partialOrderDimensionDec, bitDecode_bitEncode, h]

end CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionMemNP
