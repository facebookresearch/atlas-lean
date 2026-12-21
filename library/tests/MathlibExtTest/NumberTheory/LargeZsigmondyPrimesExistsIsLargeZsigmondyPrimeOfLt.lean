/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import MathlibExt.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeOfLt
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimitiveDivisor

/-!
# Tests for the size criterion for a large Zsigmondy prime

Concrete applications of `MetaMathlibExt.exists_isLargeZsigmondyPrime_of_lt`
cover both argument orders and odd and even indices. At `(19, 1, 6)`, the
large prime satisfies the square-divisibility condition.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 7.
-/

namespace MathlibExtTest.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeOfLt

open MetaMathlibExt

example : ∃ p, IsLargeZsigmondyPrime 5 1 3 p := by
  apply exists_isLargeZsigmondyPrime_of_lt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  intro q hq
  have hq : q = 3 := (Nat.prime_dvd_prime_iff_eq
    (Nat.prime_of_mem_primeFactors hq) (by norm_num)).mp (Nat.dvd_of_mem_primeFactors hq)
  subst q
  norm_num [homogenizedCyclotomic_one_right, Polynomial.cyclotomic_three]

example : ∃ p, IsLargeZsigmondyPrime 1 5 3 p := by
  apply exists_isLargeZsigmondyPrime_of_lt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  intro q hq
  have hq : q = 3 := (Nat.prime_dvd_prime_iff_eq
    (Nat.prime_of_mem_primeFactors hq) (by norm_num)).mp (Nat.dvd_of_mem_primeFactors hq)
  subst q
  have ht : Nat.totient 3 = 2 := by decide
  norm_num [homogenizedCyclotomic, Polynomial.cyclotomic_three, ht, Finset.sum_range_succ,
    Polynomial.coeff_one, Polynomial.coeff_X]

example : ∃ p, IsLargeZsigmondyPrime 5 1 4 p := by
  apply exists_isLargeZsigmondyPrime_of_lt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  intro q hq
  have hq : q = 2 := (Nat.prime_dvd_prime_iff_eq
    (Nat.prime_of_mem_primeFactors hq) Nat.prime_two).mp
      ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow
        (by simpa using Nat.dvd_of_mem_primeFactors hq : q ∣ 2 ^ 2))
  subst q
  have hfour := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1)
    Nat.prime_two
  norm_num at hfour
  norm_num [homogenizedCyclotomic_one_right, hfour]

example : ∃ p, IsLargeZsigmondyPrime 19 1 6 p ∧
    (p : ℤ) ^ 2 ∣ (19 : ℤ) ^ 6 - 1 := by
  have hphi : homogenizedCyclotomic 6 19 1 = 343 := by
    norm_num [homogenizedCyclotomic_one_right, Polynomial.cyclotomic_six]
  obtain ⟨p, hp⟩ := exists_isLargeZsigmondyPrime_of_lt (a := 19) (b := 1) (n := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro q hq
      have hprime := Nat.prime_of_mem_primeFactors hq
      have hdiv : q ∣ 2 * 3 := Nat.dvd_of_mem_primeFactors hq
      have hq : q = 2 ∨ q = 3 := by
        rcases hprime.dvd_mul.mp hdiv with htwo | hthree
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp htwo)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp hthree)
      rcases hq with rfl | rfl <;> norm_num [hphi])
  have hpd := dvd_homogenizedCyclotomic_of_isPrimitivePrimeDivisor
    (by norm_num : 0 < 19) (by norm_num : 0 < 1) (by norm_num : 19 ≠ 1)
    (by norm_num : Nat.Coprime 19 1) (by norm_num : 2 ≤ 6) hp.1
  norm_num only [Nat.cast_ofNat] at hpd
  rw [hphi] at hpd
  have hpd : p ∣ 7 ^ 3 := by exact_mod_cast hpd
  have heq : p = 7 := (Nat.prime_dvd_prime_iff_eq hp.1.prime (by norm_num)).mp
    (hp.1.prime.dvd_of_dvd_pow hpd)
  refine ⟨p, hp, ?_⟩
  rcases hp.2 with hd | hsize
  · simpa using hd
  · omega

end MathlibExtTest.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeOfLt
