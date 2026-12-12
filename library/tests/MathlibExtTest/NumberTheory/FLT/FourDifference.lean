/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FLT.FourDifference
import Mathlib.Tactic.NormNum.Basic

/-! # Tests for Fermat's equation $x^4 - y^4 = z^2$ and its corollaries -/

@[expose] public section

/-- The integer statement applied to a specific triple. -/
example : (3 : ℤ) ^ 4 - 2 ^ 4 ≠ 8 ^ 2 :=
  Int.not_pow_four_sub_pow_four_eq_sq (by norm_num) (by norm_num) (by norm_num)

/-- Boundary: positivity of `y` matters, since `1 ^ 4 - 0 ^ 4 = 1 ^ 2`. -/
example : (1 : ℤ) ^ 4 - 0 ^ 4 = 1 ^ 2 := by norm_num

/-- Boundary: positivity of `z` matters, since `1 ^ 4 - 1 ^ 4 = 0 ^ 2`. -/
example : (1 : ℤ) ^ 4 - 1 ^ 4 = 0 ^ 2 := by norm_num

/-- The rational statement excludes a rational solution with `y` and `z` nonzero. -/
example : (3 / 2 : ℚ) ^ 4 - 1 ^ 4 ≠ (1 / 2) ^ 2 := fun h => by
  rcases Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq h with h0 | h0 <;> norm_num at h0

/-- `(3, 4, 5)` is a Pythagorean triple, and indeed `4` is its only square term. -/
example : ¬ (IsSquare (3 : ℤ) ∧ IsSquare (4 : ℤ)) :=
  (PythagoreanTriple.not_two_isSquare (a := 3) (b := 4) (c := 5) (by norm_num [PythagoreanTriple])
    (by norm_num) (by norm_num) (by norm_num)).1

/-- The trivial direction: `1 = 1 ^ 4`. -/
example : ∃ n : ℕ, ∑ i ∈ Finset.Icc 1 1, i = n ^ 4 :=
  (Nat.exists_sum_Icc_eq_pow_four_iff one_pos).mpr rfl

/-- `1 + 2 + ⋯ + 8 = 36` is a square but not a fourth power. -/
example : ¬ ∃ n : ℕ, ∑ i ∈ Finset.Icc 1 8, i = n ^ 4 := fun h => by
  have := (Nat.exists_sum_Icc_eq_pow_four_iff (by norm_num)).mp h
  norm_num at this

/-- The torsion points of `y ^ 2 = x ^ 3 - x` are rational points. -/
example : (0 : ℚ) ^ 2 = (-1) ^ 3 - (-1) :=
  Rat.sq_eq_pow_three_sub_self_iff.mpr ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- `(2, √6)` is not a rational point of `y ^ 2 = x ^ 3 - x`: no rational `y` has `y ^ 2 = 6`. -/
example (y : ℚ) : y ^ 2 ≠ 2 ^ 3 - 2 := fun h => by
  have := (Rat.sq_eq_pow_three_sub_self_iff.mp h).2
  norm_num at this

/-- Contrast: `6` is a congruent number, by the `(3, 4, 5)` triangle. -/
example : ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = 6 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `1` is not a congruent number. -/
example : ¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = 1 :=
  Rat.not_exists_right_triangle_area_one
