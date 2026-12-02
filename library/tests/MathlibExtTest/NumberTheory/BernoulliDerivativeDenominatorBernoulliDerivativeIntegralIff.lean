/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for `BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff` -/

namespace MathlibExtTest.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff

open MetaMathlibExt
open Polynomial

private theorem coprimePart_values :
    bernoulliDiffDenominatorCoprimePart 1 = 1 ∧
    bernoulliDiffDenominatorCoprimePart 2 = 1 ∧
    bernoulliDiffDenominatorCoprimePart 3 = 2 := by
  have h := bernoulliDiffDenominatorCoprimePart_small
  simp only [List.cons.injEq, and_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

example : bernoulliDiffDenominatorCoprimePart 1 = 1 :=
  (bernoulli_derivative_integral_iff 1 le_rfl).1.mp
    one_mem_bernoulliIntegralDerivativeIndices_one

example : (1 + 1 : ℕ).Prime :=
  (bernoulli_derivative_integral_iff 1 le_rfl).2.2
    one_mem_bernoulliIntegralDerivativeIndices_one

example : polynomialDenominator (Polynomial.bernoulli 0) =
    UniqueFactorizationMonoid.radical 1 :=
  (bernoulli_derivative_integral_iff 1 le_rfl).2.1.mp coprimePart_values.1

-- `n = 2`: `𝔻^⊥₂ = 1`, so `B₂'(x) = 2x - 1` is integral and the denominator of `B₁(x)` is
-- `rad 2 = 2`.
example : 2 ∈ bernoulliIntegralDerivativeIndices 1 :=
  (bernoulli_derivative_integral_iff 2 (by decide)).1.mpr coprimePart_values.2.1

example : polynomialDenominator (Polynomial.bernoulli 1) =
    UniqueFactorizationMonoid.radical 2 :=
  (bernoulli_derivative_integral_iff 2 (by decide)).2.1.mp coprimePart_values.2.1

-- `n = 3`: `𝔻^⊥₃ = 2`, so `B₃'(x) = 3x² - 3x + 1/2` is not integral and the denominator of
-- `B₂(x)` (which is 6) is not `rad 3 = 3`.
example : 3 ∉ bernoulliIntegralDerivativeIndices 1 := by
  intro h
  have h' := (bernoulli_derivative_integral_iff 3 (by decide)).1.mp h
  rw [coprimePart_values.2.2] at h'
  contradiction

example : polynomialDenominator (Polynomial.bernoulli 2) ≠
    UniqueFactorizationMonoid.radical 3 := by
  intro h
  have h' := (bernoulli_derivative_integral_iff 3 (by decide)).2.1.mpr h
  rw [coprimePart_values.2.2] at h'
  contradiction

-- The coefficients of B₂ from constant to leading term are 1/6, -1, 1.
private theorem denom_bernoulli_two : polynomialDenominator (Polynomial.bernoulli 2) = 6 := by
  have h₂ : _root_.bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  apply Nat.dvd_antisymm
  · rw [polynomialDenominator_dvd_iff]
    intro i
    by_cases hi : i ≤ 2
    · interval_cases i <;>
        norm_num [coeff_bernoulli, h₂, _root_.bernoulli_one, _root_.bernoulli_zero]
    · simp [coeff_bernoulli, hi]
  · have h := coeff_den_dvd_polynomialDenominator (Polynomial.bernoulli 2) 0
    norm_num [coeff_bernoulli, h₂] at h
    exact h

-- B₃′ = 3B₂ has denominator 2; B₄″ = 12B₂ has denominator 1.
example : polynomialDenominator (derivative (Polynomial.bernoulli 3)) = 2 := by
  rw [derivative_bernoulli, polynomialDenominator_natCast_mul, denom_bernoulli_two]
  decide

example : polynomialDenominator (derivative^[2] (Polynomial.bernoulli 4)) = 1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_bernoulli,
    ← C_eq_natCast, derivative_C_mul, derivative_bernoulli, C_eq_natCast, ← mul_assoc,
    ← Nat.cast_mul, polynomialDenominator_natCast_mul, denom_bernoulli_two]
  decide

-- Scaling by zero leaves denominator 6 / gcd(6, 0) = 1; computing the zero polynomial agrees.
example : polynomialDenominator (((0 : ℕ) : ℚ[X]) * Polynomial.bernoulli 2) = 1 := by
  rw [polynomialDenominator_natCast_mul, denom_bernoulli_two]
  decide

example : polynomialDenominator (((0 : ℕ) : ℚ[X]) * Polynomial.bernoulli 2) = 1 := by
  rw [Nat.cast_zero, zero_mul, polynomialDenominator_eq_one_iff]
  simp

-- A second derivative of the linear polynomial B₁ vanishes.
example : polynomialDenominator (derivative^[2] (Polynomial.bernoulli 1)) = 1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.bernoulli_one,
    derivative_sub, derivative_X, derivative_C, sub_zero, derivative_one,
    polynomialDenominator_eq_one_iff]
  simp

-- Compute the two least common denominators directly from the seven coefficients.
private theorem denom_bernoulli_six :
    polynomialDenominator (Polynomial.bernoulli 6) = 42 ∧
    polynomialDenominator ((56 : ℚ[X]) * Polynomial.bernoulli 6) = 3 := by
  have compute (a m : ℕ) (h0 : ((a : ℚ) * _root_.bernoulli 6).den = m)
      (h : ∀ i ≤ 6, ((a : ℚ) * (_root_.bernoulli (6 - i) * ((6 : ℕ).choose i : ℚ))).den ∣ m) :
      polynomialDenominator ((a : ℚ[X]) * Polynomial.bernoulli 6) = m := by
    apply Nat.dvd_antisymm
    · rw [polynomialDenominator_dvd_iff]
      intro i
      by_cases hi : i ≤ 6
      · simpa only [coeff_natCast_mul, coeff_bernoulli, ite_eq_left hi] using h i hi
      · simp [coeff_bernoulli, hi]
    · have hd := coeff_den_dvd_polynomialDenominator ((a : ℚ[X]) * Polynomial.bernoulli 6) 0
      simpa [coeff_bernoulli, h0] using hd
  have h₁ := compute 1 42 (by decide +kernel) (by
    intro i hi
    interval_cases i <;> decide +kernel)
  have h₅₆ := compute 56 3 (by decide +kernel) (by
    intro i hi
    interval_cases i <;> decide +kernel)
  exact ⟨by simpa using h₁, h₅₆⟩

-- B₈″ = 56B₆. The original denominator is 42, the coprime part at 7 is 6,
-- and the filtered product keeps only 3: the other eligible digit prime, 2, divides 56.
example :
    let D := polynomialDenominator (derivative^[2] (Polynomial.bernoulli 8))
    D = 3 ∧
      D = polynomialDenominator (Polynomial.bernoulli (8 - 2)) /
        Nat.gcd (polynomialDenominator (Polynomial.bernoulli (8 - 2))) ((8 : ℕ).descFactorial 2) ∧
      D = bernoulliDiffDenominatorCoprimePart (8 - 2 + 1) /
        Nat.gcd (bernoulliDiffDenominatorCoprimePart (8 - 2 + 1)) ((8 : ℕ).descFactorial (2 - 1)) ∧
      D = ∏ p ∈ (Finset.range (8 + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ (8 : ℕ).descFactorial 2 ∧
        p ≤ (Nat.digits p (8 - 2 + 1)).sum), p ∧
      (∀ p : ℕ, p.Prime → p ≤ 2 → ¬ p ∣ D) := by
  have hder : polynomialDenominator (derivative^[2] (Polynomial.bernoulli 8)) = 3 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_bernoulli,
      ← C_eq_natCast, derivative_C_mul, derivative_bernoulli, C_eq_natCast, ← mul_assoc,
      ← Nat.cast_mul]
    exact denom_bernoulli_six.2
  have hcop : bernoulliDiffDenominatorCoprimePart 7 = 6 := by
    rw [bernoulliDiffDenominatorCoprimePart_eq_prod]
    decide +kernel
  dsimp only
  rw [hder, show (8 : ℕ) - 2 = 6 by decide, denom_bernoulli_six.1,
    show (6 : ℕ) + 1 = 7 by decide, hcop]
  refine ⟨rfl, by decide, by decide, by decide +kernel, ?_⟩
  intro p hp hle
  have hp2 : p = 2 := le_antisymm hle hp.two_le
  subst p
  decide

example : ¬ 2 ∣ polynomialDenominator (derivative^[2] (Polynomial.bernoulli 4)) :=
  (bernoulli_higher_derivative_denominator 2 4 (by decide) (by decide)).2.2.1 2 Nat.prime_two le_rfl

end MathlibExtTest.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff
