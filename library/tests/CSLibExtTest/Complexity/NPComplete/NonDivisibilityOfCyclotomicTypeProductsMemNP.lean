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
example : verify
    (bitEncode (([2], [3]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((2, [1], [(1, 1)]) : Cert)) = true := by
  simp only [verify]
  rw [countPosRaw_length (qs := [1])] <;> decide

-- Wrong quotient on `([2], [3])`: `2 * 0 + 1 ≠ 3`.
example : verify
    (bitEncode (([2], [3]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((2, [1], [(1, 0)]) : Cert)) = false := by
  simp only [verify]
  rw [countPosRaw_length (qs := [1])] <;> decide

-- Noncanonical input decoding to `([2, 3], [3])` with valid certificate `d = 2`.
example : verify
    (noncanonYes, bitEncode ((2, [1, 0], [(1, 1)]) : Cert)) = true := by
  simp only [verify]
  rw [countPosRaw_length (qs := [1, 0])] <;> decide

-- Empty second list `([4], [])` with valid certificate `d = 1`.
example : verify
    (bitEncode (([4], []) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((1, [4], []) : Cert)) = true := by
  simp only [verify]
  rw [countPosRaw_length (qs := [4])] <;> decide

-- Empty first list `([], [3])` cannot satisfy the strict count inequality.
example : verify
    (bitEncode (([], [3]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((1, [], [(0, 0)]) : Cert)) = false := by
  simp only [verify]
  rw [countPosRaw_length (qs := [])] <;> decide

-- Nontrivial no-instance `([2, 3], [6, 6])`: `d = 2` divides 1 entry of `a` and 2 of `b`.
example : verify
    (bitEncode (([2, 3], [6, 6]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((2, [1, 0], [(0, 0), (0, 0)]) : Cert)) = false := by
  simp only [verify]
  rw [countPosRaw_length (qs := [1, 0])] <;> decide

-- Malformed instance with zero exponent in the second list is rejected.
example : verify
    (bitEncode (([2], [0]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((2, [1], [(0, 0)]) : Cert)) = false := by decide

-- Zero divisor `d = 0` is rejected.
example : verify
    (bitEncode (([2], [3]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      bitEncode ((0, [1], [(1, 1)]) : Cert)) = false := by decide

-- Truncated input bitstring is rejected.
example : verify
    ([true, false, true], bitEncode ((2, [1], [(1, 1)]) : Cert)) = false := by decide

-- Truncated certificate bitstring is rejected.
example : verify
    (bitEncode (([2], [3]) : NonDivisibilityOfCyclotomicTypeProductsInstance),
      [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsMemNP
