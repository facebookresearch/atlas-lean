/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoPowThreePowSixPowEqSqSolutions

/-! # Examples for the exponential equations for the prime pair (2, 3) -/

open MetaMathlibExt

example : (2 : ℤ) ^ 0 + 3 ^ 1 = (2 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.1 0 1 2).2 (Or.inl rfl)

example : (2 : ℤ) ^ 3 + 3 ^ 0 = (3 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.1 3 0 3).2 (Or.inr (Or.inl rfl))

example : (2 : ℤ) ^ 4 + 3 ^ 2 = (5 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.1 4 2 5).2 (Or.inr (Or.inr rfl))

example : (2 : ℤ) ^ 2 + 3 ^ 2 ≠ (3 : ℤ) ^ 2 := by
  intro h
  have hs := (two_pow_three_pow_six_pow_eq_sq_solutions.1 2 2 3).1 h
  simp at hs

example : (2 : ℤ) ^ 0 - 3 ^ 0 = (0 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.1 0 0 0).2 (Or.inl rfl)

example : (2 : ℤ) ^ 1 - 3 ^ 0 = (1 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.1 1 0 1).2 (Or.inr (Or.inl rfl))

example : (2 : ℤ) ^ 2 - 3 ^ 1 = (1 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.1 2 1 1).2 (Or.inr (Or.inr rfl))

example : (2 : ℤ) ^ 4 - 3 ^ 2 ≠ (3 : ℤ) ^ 2 := by
  intro h
  have hs := (two_pow_three_pow_six_pow_eq_sq_solutions.2.1 4 2 3).1 h
  simp at hs

example : -(2 : ℤ) ^ 0 + 3 ^ 0 = (0 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.1 0 0 0).2 (Or.inl rfl)

example : -(2 : ℤ) ^ 1 + 3 ^ 1 = (1 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.1 1 1 1).2 (Or.inr (Or.inl rfl))

example : -(2 : ℤ) ^ 1 + 3 ^ 3 = (5 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.1 1 3 5).2 (Or.inr (Or.inr (Or.inl rfl)))

example : -(2 : ℤ) ^ 3 + 3 ^ 2 = (1 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.1 3 2 1).2
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

example : -(2 : ℤ) ^ 5 + 3 ^ 4 = (7 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.1 5 4 7).2
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

example : -(2 : ℤ) ^ 2 + 3 ^ 2 ≠ (2 : ℤ) ^ 2 := by
  intro h
  have hs := (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.1 2 2 2).1 h
  simp at hs

example : (2 : ℤ) ^ 3 + 6 ^ 0 = (3 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.1 3 0 3).2 (Or.inl rfl)

example : (2 : ℤ) ^ 6 + 6 ^ 2 = (10 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.1 6 2 10).2 (Or.inr rfl)

example : (2 : ℤ) ^ 2 + 6 ^ 1 ≠ (3 : ℤ) ^ 2 := by
  intro h
  have hs := (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.1 2 1 3).1 h
  simp at hs

example : (2 : ℤ) ^ 0 - 6 ^ 0 = (0 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.1 0 0 0).2 (Or.inl rfl)

example : (2 : ℤ) ^ 1 - 6 ^ 0 = (1 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.1 1 0 1).2 (Or.inr rfl)

example : (2 : ℤ) ^ 4 - 6 ^ 1 ≠ (2 : ℤ) ^ 2 := by
  intro h
  have hs := (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.1 4 1 2).1 h
  simp at hs

example : -(2 : ℤ) ^ 0 + 6 ^ 0 = (0 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2 0 0 0).2 (Or.inl rfl)

example : -(2 : ℤ) ^ 1 + 6 ^ 1 = (2 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2 1 1 2).2 (Or.inr (Or.inl rfl))

example : -(2 : ℤ) ^ 5 + 6 ^ 2 = (2 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2 5 2 2).2 (Or.inr (Or.inr (Or.inl rfl)))

example : -(2 : ℤ) ^ 9 + 6 ^ 4 = (28 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2 9 4 28).2
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

example : -(2 : ℤ) ^ 5 + 6 ^ 5 = (88 : ℤ) ^ 2 :=
  (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2 5 5 88).2
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

example : -(2 : ℤ) ^ 3 + 6 ^ 2 ≠ (5 : ℤ) ^ 2 := by
  intro h
  have hs := (two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2 3 2 5).1 h
  simp at hs
