/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialPrimeDivisors

import Mathlib.Algebra.Polynomial.Monic

open MetaMathlibExt Polynomial

example : {n : ℕ | ∃ a b : ℤ, 1 < a ∧ 1 < b ∧ (n:ℤ) = a*b}.Infinite := by
  simpa using goldbach_infinite_composite_values (X : ℤ[X]) (by simp) (by simp)

-- A polynomial with an integer root must still produce nonzero divisible values.
example : {p : ℕ | p.Prime ∧ ¬p ≡ 1 [MOD 4] ∧ ∃ n : ℕ,
    ((X - 1 : ℤ[X]).eval (n:ℤ)) ≠ 0 ∧ (p:ℤ) ∣ (X - 1 : ℤ[X]).eval (n:ℤ)}.Infinite := by
  apply bauer_prime_divisors_of_negative_constant (X - 1 : ℤ[X]) _ _ (by decide)
  · rw [← C_1 (R := ℤ), (monic_X_sub_C (1:ℤ)).leadingCoeff]; decide
  · simp
