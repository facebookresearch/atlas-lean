/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUSumTwoMulPrimePowDvd

/-!
# Tests for prime-power divisibility of Lucas sums

The Pell sequence $U(2, -1)$ meets the hypotheses at the even prime $\ell = 2$ with $e = 1$,
which the source's statement excludes, and the sequence $U(3, -1)$ meets them at $\ell = 3$ with
$e = 1$; direct sums agree with the theorem in both cases. The Fibonacci sequence $U(1, -1)$ meets
the other hypotheses at $\ell = 3$ with $e = 0$, and there $3$ does not divide
$U_1 + \cdots + U_6 = 20$, so the hypothesis $e \ge 1$ cannot be dropped.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUSumTwoMulPrimePowDvd

open MetaMathlibExt

private def pellParams : LucasSequenceParams := ⟨2, -1, by decide⟩
private def threeParams : LucasSequenceParams := ⟨3, -1, by decide⟩

-- The even prime: `2 ∣ P = 2`, `4 ∤ P` and `-Q = 1 ≡ 1 (mod 4)`.
private theorem pell_two :
    ((2 : ℤ) ^ 1 ∣ pellParams.p - pellParams.q - 1 ∧
        ¬ (2 : ℤ) ^ (1 + 1) ∣ pellParams.p - pellParams.q - 1) ∧
      ∀ m i : ℕ, (2 : ℤ) ^ i ∣ ∑ k ∈ Finset.Icc 1 (2 * m * 2 ^ i), lucasU pellParams k := by
  exact_mod_cast lucasU_sum_two_mul_prime_pow_dvd_of_prime pellParams 2 1 Nat.prime_two le_rfl
    (by decide) (by decide) (by decide)

-- `U_1 + ⋯ + U_8 = 1 + 2 + 5 + 12 + 29 + 70 + 169 + 408 = 696 = 4 * 174`.
example : ∑ k ∈ Finset.Icc 1 8, lucasU pellParams k = 696 := by decide

example : (2 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.Icc 1 8, lucasU pellParams k := pell_two.2 1 2

-- An odd prime: `3 ∣ P = 3`, `9 ∤ P` and `-Q = 1 ≡ 1 (mod 9)`.
private theorem three_three :
    ((3 : ℤ) ^ 1 ∣ threeParams.p - threeParams.q - 1 ∧
        ¬ (3 : ℤ) ^ (1 + 1) ∣ threeParams.p - threeParams.q - 1) ∧
      ∀ m i : ℕ, (3 : ℤ) ^ i ∣ ∑ k ∈ Finset.Icc 1 (2 * m * 3 ^ i), lucasU threeParams k := by
  exact_mod_cast lucasU_sum_two_mul_prime_pow_dvd_of_prime threeParams 3 1 Nat.prime_three
    le_rfl (by decide) (by decide) (by decide)

-- `U_1 + ⋯ + U_6 = 1 + 3 + 10 + 33 + 109 + 360 = 516 = 3 * 172`.
example : ∑ k ∈ Finset.Icc 1 6, lucasU threeParams k = 516 := by decide

example : (3 : ℤ) ∣ ∑ k ∈ Finset.Icc 1 6, lucasU threeParams k := by
  simpa using three_three.2 1 1

example : (3 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.Icc 1 18, lucasU threeParams k := three_three.2 1 2

-- Without `e ≥ 1`: for the Fibonacci sequence, `3 ^ 0 ∣ P = 1`, `3 ∤ P` and
-- `-Q = 1 ≡ 1 (mod 3)`, but `U_1 + ⋯ + U_6 = 20` is not divisible by `3`.
example : ¬ (3 : ℤ) ∣ ∑ k ∈ Finset.Icc 1 6, lucasU fibonacciLucasParams k := by decide

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUSumTwoMulPrimePowDvd
