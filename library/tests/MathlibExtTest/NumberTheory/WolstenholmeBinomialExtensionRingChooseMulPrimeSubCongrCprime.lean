/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCprime
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Tests for the symmetrized binomial congruence

Concrete instances exercise positive and negative upper indices with nonzero remainders,
and exact equality when the normalization binomial is zero.

## References

* Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial Coefficients*,
  INTEGERS 26 (2026), Article A32, Theorem 4 (`integers-2026-A32-thm-4`).
-/

namespace MathlibExtTest.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCprime

open MetaMathlibExt

private theorem positive_remainder_bound : (4 : ℤ) ≤ padicValRat 5 163750 := by
  have h := ringChoose_mul_prime_sub_congr_cprime 5 3 2 4 (by decide) (by decide)
  dsimp only at h
  norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ] at h
  norm_num [show Ring.choose (20 : ℤ) 10 = 184756 from by decide,
    show Ring.choose (4 : ℤ) 2 = 6 from by decide,
    show Ring.choose (1 : ℤ) 3 = 0 from by decide,
    show Ring.choose (3 : ℤ) 3 = 1 from by decide,
    show Ring.choose (10 : ℤ) 5 = 252 from by decide,
    show Ring.choose (15 : ℤ) 5 = 3003 from by decide,
    show Ring.choose (4 : ℤ) 4 = 1 from by decide,
    show Nat.factorial 2 = 2 from by decide,
    show Nat.factorial 3 = 6 from by decide] at h
  exact h

private theorem negative_remainder_bound : (4 : ℤ) ≤ padicValRat 5 (-5000) := by
  have h := ringChoose_mul_prime_sub_congr_cprime 5 3 2 (-1) (by decide) (by decide)
  dsimp only at h
  norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ] at h
  norm_num [show Ring.choose (-5 : ℤ) 10 = 1001 from by decide,
    show Ring.choose (-1 : ℤ) 2 = 1 from by decide,
    show Ring.choose (1 : ℤ) 3 = 0 from by decide,
    show Ring.choose (6 : ℤ) 3 = 20 from by decide,
    show Ring.choose (-2 : ℤ) 3 = -4 from by decide,
    show Ring.choose (10 : ℤ) 5 = 252 from by decide,
    show Ring.choose (15 : ℤ) 5 = 3003 from by decide,
    show Ring.choose (-1 : ℤ) 4 = 1 from by decide,
    show Nat.factorial 2 = 2 from by decide,
    show Nat.factorial 3 = 6 from by decide] at h
  exact h

private theorem zero_normalization_equality :
    Ring.choose (15 : ℤ) 10 = Ring.choose (15 : ℤ) 5 := by
  have h := ringChoose_mul_prime_sub_congr_cprime 5 3 2 3 (by decide) (by decide)
  dsimp only at h
  norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ] at h
  generalize ha : ((Ring.choose (15 : ℤ) 10 : ℤ) : ℚ) = a at h
  generalize hb : ((Ring.choose (15 : ℤ) 5 : ℤ) : ℚ) = b at h
  norm_num [show Ring.choose (3 : ℤ) 2 = 3 from by decide,
    show Ring.choose (1 : ℤ) 3 = 0 from by decide,
    show Ring.choose (2 : ℤ) 3 = 0 from by decide,
    show Ring.choose (3 : ℤ) 4 = 0 from by decide,
    show Nat.factorial 2 = 2 from by decide,
    show Nat.factorial 3 = 6 from by decide] at h
  have hab : a = b := sub_eq_zero.mp (by
    simpa only [sub_add_eq_sub_sub, sub_neg_eq_add, sub_add_cancel] using h)
  rw [← ha, ← hb] at hab
  exact_mod_cast hab

end MathlibExtTest.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCprime
