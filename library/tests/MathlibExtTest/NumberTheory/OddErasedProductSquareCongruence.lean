/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddErasedProductSquareCongruence
import Mathlib.Tactic.NormNum

open MetaMathlibExt Finset
open scoped BigOperators

-- At e = 2 the two erased products are 3 and 1. Their squares sum to 10, which is 2 mod 4.
example :
    (2 : ℤ) ^ (2 : ℕ) ∣ (∑ i ∈ oddBelowTwoPow 2,
      (∏ j ∈ (oddBelowTwoPow 2).erase i, (j : ℤ)) ^ 2) - (2 : ℤ) ^ (2 - 1 : ℕ) := by
  have hs : oddBelowTwoPow 2 = ({1, 3} : Finset ℕ) := by
    ext i
    simp only [mem_oddSet, Nat.odd_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs]
  decide

-- The theorem is available to clients at the smallest admissible exponent.
example : (2 : ℤ) ∣ (∑ i ∈ oddBelowTwoPow 1,
    (∏ j ∈ (oddBelowTwoPow 1).erase i, (j : ℤ)) ^ 2) - 1 := by
  simpa only [pow_one, Nat.sub_self, pow_zero] using
    sum_square_erased_oddSet_product_congr 1 (by decide)
