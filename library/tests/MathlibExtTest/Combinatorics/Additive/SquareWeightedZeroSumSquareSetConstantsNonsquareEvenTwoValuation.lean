/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsNonsquareEvenTwoValuation
import Mathlib.Tactic.NormNum

/-!
# Tests for square-weighted constants of nonsquares with even two-adic valuation

The moduli 15 and 27 have zero two-adic valuation; 12 has positive even two-adic valuation.
Each example checks the existence of a consecutive forcing length and both constants.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 22.
-/

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsNonsquareEvenTwoValuation

open MetaMathlibExt

example :
    (weightedConsecutiveDefiningSet 15 (squareSet 15)).Nonempty ∧
      weightedDavenport (zmodWeightReps (squareSet 15)) (ZMod 15) = 3 ∧
      weightedConsecutiveConstant 15 (squareSet 15) = 3 := by
  apply squareSet_constants_nonsquare_even_twoValuation 15 (by decide)
  · intro hs
    have h := Nat.isSquare_iff_even_factorization.mp hs 3 (by decide)
    have hfactor : (15 : ℕ) = 3 * 5 := by decide
    rw [hfactor, Nat.factorization_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).factorization, (by decide : Nat.Prime 5).factorization] at h
    norm_num [even_iff_two_dvd] at h
  · rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 15)]
    decide

example :
    (weightedConsecutiveDefiningSet 12 (squareSet 12)).Nonempty ∧
      weightedDavenport (zmodWeightReps (squareSet 12)) (ZMod 12) = 3 ∧
      weightedConsecutiveConstant 12 (squareSet 12) = 3 := by
  apply squareSet_constants_nonsquare_even_twoValuation 12 (by decide)
  · intro hs
    have h := Nat.isSquare_iff_even_factorization.mp hs 3 (by decide)
    have hfactor : (12 : ℕ) = 2 ^ 2 * 3 := by decide
    rw [hfactor, Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
      Nat.prime_two.factorization, (by decide : Nat.Prime 3).factorization] at h
    norm_num [even_iff_two_dvd] at h
  · have hfactor : (12 : ℕ) = 2 ^ 2 * 3 := by decide
    rw [hfactor, Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
      Nat.prime_two.factorization, (by decide : Nat.Prime 3).factorization]
    norm_num

example :
    (weightedConsecutiveDefiningSet 27 (squareSet 27)).Nonempty ∧
      weightedDavenport (zmodWeightReps (squareSet 27)) (ZMod 27) = 3 ∧
      weightedConsecutiveConstant 27 (squareSet 27) = 3 := by
  apply squareSet_constants_nonsquare_even_twoValuation 27 (by decide)
  · intro hs
    have h := Nat.isSquare_iff_even_factorization.mp hs 3 (by decide)
    have hfactor : (27 : ℕ) = 3 ^ 3 := by decide
    rw [hfactor, Nat.factorization_pow, (by decide : Nat.Prime 3).factorization] at h
    norm_num [even_iff_two_dvd] at h
  · rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 27)]
    decide

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsNonsquareEvenTwoValuation
