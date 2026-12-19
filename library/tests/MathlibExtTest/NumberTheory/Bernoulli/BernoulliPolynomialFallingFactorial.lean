/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.BernoulliPolynomialFallingFactorial
import Mathlib.Tactic.NormNum

/-! # Tests for the falling-factorial expansion of Bernoulli polynomials -/

open MathlibExt.NumberTheory.BernoulliSecondKindWanted

-- The interval of falling-factorial terms is empty at degree zero.
example : Polynomial.bernoulli 0 = 1 := by
  rw [bernoulli_poly_eq]
  simp

-- The constant term has the `B₁ = -1/2` convention.
example : Polynomial.bernoulli 1 = Polynomial.X - Polynomial.C (1 / 2 : ℚ) := by
  rw [bernoulli_poly_eq]
  simp [sub_eq_add_neg, div_eq_mul_inv, add_comm]

-- At `X = 2` the falling factorial of order three vanishes, leaving the order-two term.
example : (Polynomial.bernoulli 3).eval 2 = 3 := by
  have h₃ : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
  rw [bernoulli_poly_eq, h₃]
  norm_num [Finset.sum_Icc_succ_top, descPochhammer_succ_right, Nat.stirlingSecond_succ_succ]

-- From the Stirling recurrences the two terms are 0 and -1/2.
example : (∑ i ∈ Finset.Icc 1 2, (Nat.stirlingSecond (2 - 1) (i - 1) : ℚ) *
    (MetaMathlibExt.signedStirlingFirst i 1 : ℚ) / i) = -1 / 2 := by
  have hs : MetaMathlibExt.signedStirlingFirst 2 1 = -1 := by
    rw [MetaMathlibExt.signedStirlingFirst_succ_succ 1 0]
    simp
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1)]
  norm_num [hs, Nat.stirlingSecond_self]

-- Independently, B₁ = -1/2 and the binomial coefficient is 2.
example : (1 / (2 : ℚ)) * (Nat.choose 2 1 : ℚ) * bernoulli (2 - 1) = -1 / 2 := by
  norm_num [bernoulli_one]

example : (∑ i ∈ Finset.Icc 1 2, (Nat.stirlingSecond (2 - 1) (i - 1) : ℚ) *
    (MetaMathlibExt.signedStirlingFirst i 1 : ℚ) / i) =
    (1 / (2 : ℚ)) * (Nat.choose 2 1 : ℚ) * bernoulli (2 - 1) :=
  sum_stirlingSecond_signed_div 2 1 (by decide) (by decide)
