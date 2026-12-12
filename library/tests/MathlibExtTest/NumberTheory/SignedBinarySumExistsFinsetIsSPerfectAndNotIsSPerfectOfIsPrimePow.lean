/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedBinarySumExistsFinsetIsSPerfectAndNotIsSPerfectOfIsPrimePow
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import MathlibExt.NumberTheory.SignedBinarySum

/-!
# Tests for S-perfect numbers from prime factors and prime powers

The two-prime case on `12 = 2 ^ 2 * 3` and the prime-power case on `8 = 2 ^ 3`.
-/

namespace MathlibExtTest.NumberTheory
namespace SignedBinarySumExistsFinsetIsSPerfectAndNotIsSPerfectOfIsPrimePow

-- `12` has two distinct prime factors, so it is `S`-perfect for some finite `S`.
example : ∃ S : Finset ℤ, S.card ≤ (12 : ℤ).natAbs.divisors.card - 2 ∧
    MetaMathlibExt.IsSPerfect (S : Set ℤ) 12 := by
  apply MetaMathlibExt.exists_finset_isSPerfect_and_not_isSPerfect_of_isPrimePow.1
  change 1 < (12).primeFactors.card
  apply Finset.one_lt_card.mpr
  refine ⟨2, ?_, 3, ?_, by decide⟩
  · exact Nat.Prime.mem_primeFactors Nat.prime_two (by decide) (by decide)
  · exact Nat.Prime.mem_primeFactors Nat.prime_three (by decide) (by decide)

-- `8` is a non-prime prime power, so it is not `S`-perfect for any `S`.
example (S : Set ℤ) : ¬ MetaMathlibExt.IsSPerfect S 8 := by
  apply MetaMathlibExt.exists_finset_isSPerfect_and_not_isSPerfect_of_isPrimePow.2
  change IsPrimePow 8
  rw [isPrimePow_nat_iff]
  exact ⟨2, 3, Nat.prime_two, by decide, by decide⟩

end SignedBinarySumExistsFinsetIsSPerfectAndNotIsSPerfectOfIsPrimePow
end MathlibExtTest.NumberTheory
