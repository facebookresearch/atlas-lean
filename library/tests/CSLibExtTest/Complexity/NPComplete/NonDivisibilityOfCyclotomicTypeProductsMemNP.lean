/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsMemNP

/-! # Tests for the NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS verifier -/

namespace CSLibExtTest.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts

example : nonDivisibilityOfCyclotomicTypeProductsDec ∈ Cslib.Complexity.NP :=
  nonDivisibilityOfCyclotomicTypeProducts_mem_NP

/-- Noncanonical encoding of `([2, 3], [3])`, using `[false]` for `2`. -/
private def noncanonYes : List Bool :=
  delimit (delimit [false] ++ delimit (bitEncode (3 : ℕ))) ++ bitEncode ([3] : List ℕ)

-- Valid witness `d = 2` on `([2], [3])`: `2 * 1 = 2`, `2 * 1 + 1 = 3` (`0 < 1 < 2`).
example : verify (([2], [3]), (2, [1], [(1, 1)])) = true := by decide

-- Wrong quotient on `([2], [3])`: `2 * 0 + 1 ≠ 3`.
example : verify (([2], [3]), (2, [1], [(1, 0)])) = false := by decide

-- Noncanonical input decoding to `([2, 3], [3])` with valid certificate `d = 2`.
example : nonDivisibilityOfCyclotomicTypeProductsDec noncanonYes = true := by
  have h : bitDecode noncanonYes = some ([2, 3], [3]) := by decide
  simpa [nonDivisibilityOfCyclotomicTypeProductsDec, h] using
    sound (i := ([2, 3], [3])) (c := (2, [1, 0], [(1, 1)])) (by decide)

-- Empty second list `([4], [])` with valid certificate `d = 1`.
example : verify (([4], []), (1, [4], [])) = true := by decide

-- Empty first list `([], [3])` cannot satisfy the strict count inequality.
example : verify (([], [3]), (1, [], [(0, 0)])) = false := by decide

-- Nontrivial no-instance `([2, 3], [6, 6])`: `d = 2` divides 1 entry of `a` and 2 of `b`.
example : verify (([2, 3], [6, 6]), (2, [1, 0], [(0, 0), (0, 0)])) = false := by decide

-- Malformed instance with zero exponent in the second list is rejected.
example : verify (([2], [0]), (2, [1], [(0, 0)])) = false := by decide

-- Zero divisor `d = 0` is rejected.
example : verify (([2], [3]), (0, [1], [(1, 1)])) = false := by decide

-- Truncated input bitstring is rejected.
example : nonDivisibilityOfCyclotomicTypeProductsDec [true, false, true] = false := by
  have h : bitDecode (α := NonDivisibilityOfCyclotomicTypeProductsInstance)
      [true, false, true] = none := by decide
  rw [nonDivisibilityOfCyclotomicTypeProductsDec, h]

-- Truncated certificate bitstring is rejected.
example : bitDecode (α := Cert) [true] = none := by decide

end CSLibExtTest.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsMemNP
