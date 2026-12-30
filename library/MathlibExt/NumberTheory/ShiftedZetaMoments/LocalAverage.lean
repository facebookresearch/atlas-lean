/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.FourthRoots
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential averages at one prime

For real amplitudes `a, b` and a uniform fourth root `Z`, we bound the average of
`exp(2 Re(a Z + b Z²))` by `exp(a² + (2b + a²)² / 2)`. A second estimate for any
real scale `z` bounds the average of `exp(2z Re(a Z + b Z²))` by `exp(2 z² (a² + b²))`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex
open scoped BigOperators

private lemma average_formula (a b z : ℝ) :
    (𝔼 j : Fin 4, Real.exp (2 * z *
      ((a : ℂ) * I ^ j.val + (b : ℂ) * (I ^ j.val) ^ 2).re)) =
    (Real.exp (2 * z * b) * Real.cosh (2 * z * a) + Real.exp (-(2 * z * b))) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Real.cosh_eq]
  norm_num [pow_succ, I_mul_I, add_re, mul_re]
  simp only [mul_add, Real.exp_add, mul_neg]
  ring

/-- On a uniform fourth root `Z`, the mean of `exp(2 Re(a Z + b Z²))` for real amplitudes
is at most `exp(a² + (2b + a²)² / 2)`, by two uses of `Real.cosh_le_exp_half_sq`. -/
theorem average_exp_sharp (a b : ℝ) :
    (𝔼 j : Fin 4, Real.exp (2 *
      ((a : ℂ) * I ^ j.val + (b : ℂ) * (I ^ j.val) ^ 2).re)) ≤
      Real.exp (a ^ 2 + (2 * b + a ^ 2) ^ 2 / 2) := by
  have he := average_formula a b 1
  simp only [mul_one] at he
  rw [he]
  calc
    _ ≤ (Real.exp (2 * b) * Real.exp ((2 * a) ^ 2 / 2) + Real.exp (-(2 * b))) / 2 := by
      gcongr
      exact Real.cosh_le_exp_half_sq _
    _ = Real.exp (a ^ 2) * Real.cosh (2 * b + a ^ 2) := by
      rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le

/-- For real amplitudes and any real scale `z`, the average of
`exp(2 z Re(a Z + b Z²))` on fourth roots of unity is bounded by
`exp(2 z² (a² + b²))`, by `Real.cosh_le_exp_half_sq`. -/
theorem average_exp_scaled (a b z : ℝ) :
    (𝔼 j : Fin 4, Real.exp (2 * z *
      ((a : ℂ) * I ^ j.val + (b : ℂ) * (I ^ j.val) ^ 2).re)) ≤
      Real.exp (2 * z ^ 2 * (a ^ 2 + b ^ 2)) := by
  rw [average_formula]
  calc
    _ ≤ Real.exp ((2 * z * a) ^ 2 / 2) * Real.cosh (2 * z * b) := by
      rw [Real.cosh_eq (2 * z * b), ← mul_div_assoc, mul_add,
        mul_comm (Real.exp ((2 * z * a) ^ 2 / 2))]
      refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num : (0 : ℝ) ≤ 2)
      · exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
      · exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr (by positivity))
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _)
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
