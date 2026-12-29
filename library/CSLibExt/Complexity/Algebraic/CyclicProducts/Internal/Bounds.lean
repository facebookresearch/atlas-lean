/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer bounds for costs of label sequences

The costs use units of one billionth. The fixed-point exponential routines use
only natural-number arithmetic, with opposite directions of rounding throughout.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

@[expose] public section

/-- One unit of logarithmic cost is represented by a billion ticks. -/
abbrev unitCost : ℕ := 1000000000
/-- Fixed-point values are scaled by `10^30`. -/
abbrev digits : ℕ := 10 ^ 30
/-- The exponential estimates use 36 squarings. -/
abbrev rounds : ℕ := 36
/-- The initial denominator scales `unitCost` by `2^rounds`. -/
abbrev denom : ℕ := unitCost * 2 ^ rounds

/-- Start with a scaled reciprocal and round up at each squaring. -/
def above (z : ℕ) : ℕ → ℕ
  | 0 => (digits * denom) ⌈/⌉ (denom + z)
  | n + 1 => let x := above z n; (x * x) ⌈/⌉ digits

/-- Start with a truncated linear estimate and round down at each squaring. -/
def below (z : ℕ) : ℕ → ℕ
  | 0 => (digits * (denom - z)) / denom
  | n + 1 => let x := below z n; x * x / digits

/-- The discount for `z` ticks is `exp (-z / unitCost)`. -/
noncomputable def discount (z : ℕ) := Real.exp (-(z : ℝ) / unitCost)

private theorem up_bound (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ ((a ⌈/⌉ b : ℕ) : ℝ) * b := by
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  exact_mod_cast (show a ≤ (a ⌈/⌉ b) * b by rw [Nat.ceilDiv_eq_add_pred_div]; omega)

private theorem low_bound (a b : ℕ) : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

private theorem den_pos : 0 < (denom : ℝ) := by positivity
private theorem dig_pos : 0 < (digits : ℝ) := by positivity

private theorem scaled_bound (z n : ℕ) :
    ((below z n : ℝ) / digits ≤ Real.exp (-(z : ℝ) / denom) ^ (2 ^ n : ℕ)) ∧
    (Real.exp (-(z : ℝ) / denom) ^ (2 ^ n : ℕ) ≤ (above z n : ℝ) / digits) := by
  have hd := dig_pos
  have hp := den_pos
  induction n with
  | zero =>
    rw [pow_zero, pow_one, below, above]
    constructor
    · by_cases hz : z ≤ denom
      · have div := low_bound (digits * (denom - z)) denom
        rw [Nat.cast_mul digits (denom - z), Nat.cast_sub hz] at div
        apply le_trans _ (Real.add_one_le_exp _)
        rw [div_le_iff₀ hd]
        field_simp
        nlinarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hz), mul_zero, Nat.zero_div, Nat.cast_zero,
          zero_div]
        exact (Real.exp_pos _).le
    · have hu := up_bound (digits * denom) (denom + z) (by positivity)
      rw [Nat.cast_mul, Nat.cast_add] at hu
      rw [neg_div, Real.exp_neg, div_eq_mul_inv]
      apply le_trans (inv_anti₀ (by positivity) (Real.add_one_le_exp _))
      field_simp
      nlinarith
  | succ n ih =>
    rw [pow_succ, pow_mul, below, above]
    constructor
    · apply le_trans _ (pow_le_pow_left₀ (by positivity) ih.1 2)
      rw [div_pow]
      have h := low_bound (below z n * below z n) digits
      rw [Nat.cast_mul] at h
      rw [sq, sq]
      exact (div_le_div_iff₀ hd (by positivity)).mpr (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hd.le)
    · apply le_trans (pow_le_pow_left₀ (by positivity) ih.2 2)
      rw [div_pow]
      have h := up_bound (above z n * above z n) digits (by positivity)
      rw [Nat.cast_mul] at h
      rw [sq, sq]
      exact (div_le_div_iff₀ (by positivity) hd).mpr (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hd.le)

/-- After `rounds` squarings, the two estimates divided by `digits` bracket the discount. -/
theorem discount_bounds (z : ℕ) :
    (below z rounds : ℝ) / digits ≤ discount z ∧ discount z ≤ (above z rounds : ℝ) / digits := by
  have h := scaled_bound z rounds
  rw [← Real.exp_nat_mul, show ((2 ^ rounds : ℕ) : ℝ) * (-(z : ℝ) / denom) =
    -(z : ℝ) / unitCost by unfold denom; push_cast; field_simp] at h
  exact h

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
