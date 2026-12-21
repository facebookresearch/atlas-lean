/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedMemNP

/-! # Tests for fixed-bound partial order dimension membership -/

namespace CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionFixedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

example (K : ℕ) (h : 3 ≤ K) : partialOrderDimensionFixedDec K ∈ Cslib.Complexity.NP :=
  partialOrderDimensionFixed_mem_NP K h

private abbrev antichain := [[false, false], [false, false]]
private abbrev witness : Certificate := (2, [1], [[0, 1], [1, 0]])

-- Replace the fixed square root by its value before reducing the frame loops.
private theorem sqrt_three : Nat.sqrt (4 - 1) = 1 := (Nat.eq_sqrt'.mpr (by decide)).symm
private theorem sqrt_four : Nat.sqrt (5 - 1) = 2 := (Nat.eq_sqrt'.mpr (by decide)).symm
private theorem sqrt_two : Nat.sqrt (3 - 1) = 1 := (Nat.eq_sqrt'.mpr (by decide)).symm

-- Opposite orders realize the antichain even at the boundary K = n².
example : verify 4 (bitEncode antichain, bitEncode witness) = true := by
  rw [verify, check, sqrt_three]
  decide

example : verify 5 (bitEncode antichain, bitEncode witness) = false := by
  rw [verify, check, sqrt_four]
  decide

-- A single order instead realizes the corresponding chain.
example : verify 3 (bitEncode [[false, true], [false, false]],
    bitEncode ((2, [1], [[0, 1]]) : Certificate)) = true := by
  rw [verify, check, sqrt_two]
  decide
example : verify 3 (bitEncode antichain,
    bitEncode ((2, [1], [[0, 1]]) : Certificate)) = false := by
  rw [verify, check, sqrt_two]
  decide

-- A constant rank table gives the right comparisons but is not a permutation.
example : verify 3 (bitEncode antichain,
    bitEncode ((2, [1], [[0, 0]]) : Certificate)) = false := by
  rw [verify, check, sqrt_two]
  decide

-- A repeated vertex cannot hide a matrix entry, nor can an empty family realize loops.
example : verify 3 (bitEncode antichain,
    bitEncode ((2, [0], [[0, 1]]) : Certificate)) = false := by
  rw [verify, check, sqrt_two]
  decide
example : verify 3 (bitEncode [[true, true], [true, true]],
    bitEncode ((2, [1], []) : Certificate)) = false := by
  rw [verify, check, sqrt_two]
  decide

-- Reject both a ragged matrix and an incomplete frame.
example : verify 3 (bitEncode [[false, false], [false]], bitEncode witness) = false := by
  rw [verify, check, sqrt_two]
  decide
example : verify 3 ([true], bitEncode witness) = false := by
  rw [verify, check, sqrt_two]
  decide

end CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionFixedMemNP
