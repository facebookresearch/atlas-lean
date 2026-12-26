/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumLtOfSingleOddExponent

/-!
# Prime reciprocal sums in prime-times-square form

Derive the bound with the distinguished prime removed for primitive non-deficient
numbers `t^(2k+1) * m²`, where `t` is prime and coprime to `m`, the least prime factor
is at least 11, and twice the least prime factor is at most `t + 2`. The exponent
hypotheses are obtained from the coprime factorization, rather than assumed.

## References

* Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd Perfect or Odd
  Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59 (arXiv:2402.14234v5),
  Proposition 4.
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MathlibExtTest.NumberTheory.ArithmeticFunction

namespace OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumLtOfSingleOddExponent

example (t m k : ℕ) (ht : t.Prime) (hcop : t.Coprime m)
    (hn : IsPrimitiveNondeficient (t ^ (2 * k + 1) * m ^ 2))
    (h11 : 11 ≤ (t ^ (2 * k + 1) * m ^ 2).minFac)
    (hpt : 2 * (t ^ (2 * k + 1) * m ^ 2).minFac ≤ t + 2) :
    ∑ p ∈ (t ^ (2 * k + 1) * m ^ 2).primeFactors.erase t, (1 : ℝ) / p <
      Real.log 2 - 1 / (t : ℝ) -
        11 / (50 * ((t ^ (2 * k + 1) * m ^ 2).minFac : ℝ) ^ 2) := by
  have hfac (p : ℕ) : (t ^ (2 * k + 1) * m ^ 2).factorization p =
      (if t = p then 2 * k + 1 else 0) + 2 * m.factorization p := by
    rw [Nat.factorization_mul_of_coprime (hcop.pow _ _), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, ht.factorization]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero]
    by_cases hp : p = t
    · simp [hp]
    · simp [hp, Ne.symm hp]
  have hmt : m.factorization t = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (ht.coprime_iff_not_dvd.mp hcop)
  have htmem : t ∈ (t ^ (2 * k + 1) * m ^ 2).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨ht, ?_, hn.1.1⟩
    refine ⟨t ^ (2 * k) * m ^ 2, ?_⟩
    rw [pow_succ]
    ring
  have htodd : Odd ((t ^ (2 * k + 1) * m ^ 2).factorization t) := by
    rw [hfac, hmt]
    simp only [↓reduceIte, mul_zero, add_zero]
    exact ⟨k, by omega⟩
  have heven : ∀ p ∈ (t ^ (2 * k + 1) * m ^ 2).primeFactors, p ≠ t →
      Even ((t ^ (2 * k + 1) * m ^ 2).factorization p) := by
    intro p _ hpt
    rw [hfac]
    simp only [hpt.symm, ↓reduceIte, zero_add]
    exact even_two_mul _
  have h := MetaMathlibExt.primitiveNondeficient_primeReciprocalSum_lt_of_single_odd_exponent
    (t ^ (2 * k + 1) * m ^ 2) t hn htmem htodd heven h11 hpt
  rw [← Finset.sum_erase_add _ _ htmem] at h
  linarith

end OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumLtOfSingleOddExponent

end MathlibExtTest.NumberTheory.ArithmeticFunction
