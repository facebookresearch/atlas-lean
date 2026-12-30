/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.ConstantPellParameter

/-!
# Constant Pell parameters over the rationals
-/

open Polynomial

/-- With `a = 2`, every solution over `ℚ` is constant; here `Y` and `Z`. -/
example {P Q R S T : ℚ[X]} (hpell : P ^ 2 - C ((2 : ℚ) ^ 2 - 1) * Q ^ 2 = 1)
    (hZ : Q - C ((2 : ℚ) - 1) * R = T) (hTS : T * S = 1) : (∃ y, Q = C y) ∧ ∃ z, R = C z := by
  obtain ⟨-, hQ, hR, -, -⟩ := constantPellParameter_eq_C (by norm_num) (by norm_num) hpell hZ hTS
  exact ⟨hQ, hR⟩

/-- A constant solution with `a = 2`: `X = 2`, `Y = 1`, `Z = 0`, `U = V = 1`. -/
example : (C 2 : ℚ[X]) ^ 2 - C ((2 : ℚ) ^ 2 - 1) * (C 1) ^ 2 = 1 ∧
    (C 1 : ℚ[X]) - C ((2 : ℚ) - 1) * C 0 = C 1 ∧ (C 1 : ℚ[X]) * C 1 = 1 := by
  refine ⟨?_, by simp, by simp⟩
  rw [← C_pow, ← C_pow, ← C_mul, ← C_sub]
  norm_num

/-- The hypothesis `a ≠ 1` is needed: with `a = 1`, the constants `X = Y = U = V = 1` and the
nonconstant `Z = t` satisfy the three equations. -/
example : (1 : ℚ[X]) ^ 2 - C ((1 : ℚ) ^ 2 - 1) * 1 ^ 2 = 1 ∧
    (1 : ℚ[X]) - C ((1 : ℚ) - 1) * X = 1 ∧ (1 : ℚ[X]) * 1 = 1 ∧ ¬ ∃ z, (X : ℚ[X]) = C z := by
  refine ⟨by simp, by simp, by simp, fun ⟨z, hz⟩ => X_ne_C z hz⟩
