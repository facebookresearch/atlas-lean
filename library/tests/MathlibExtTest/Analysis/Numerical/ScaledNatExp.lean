/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ScaledNatExp

/-! # Tests for fixed-point bounds for the exponential function -/

namespace MathlibExtTest.Analysis.Numerical.ScaledNatExp

open ScaledNat

-- `e ≤ 2.7183`, checked by the kernel on the upper evaluator.
example : Real.exp 1 ≤ 27183 / 10000 := by
  have h := exp_le_toReal_expUb (x := 1) (a := scale) (by norm_num) (by rw [toReal_scale])
    (by norm_num)
  have := (toReal_le_div_iff (u := expUb scale) (n := 27183) (d := 10000) (by norm_num)).2
    (by decide +kernel)
  push_cast at this
  linarith

-- `e ≥ 2.717`, checked by the kernel on the lower evaluator.
example : 2717 / 1000 ≤ Real.exp 1 := by
  have h := toReal_expLb_le_exp (x := 1) (a := scale) (by rw [toReal_scale])
  have := (div_le_toReal_iff (u := expLb scale) (n := 2717) (d := 1000) (by norm_num)).2
    (by decide +kernel)
  push_cast at this
  linarith

-- `exp 10 ≤ 22027`, with six halvings before the Taylor bound.
example : Real.exp 10 ≤ 22027 := by
  have h10 : toReal (10 * scale) = 10 := by
    unfold toReal; push_cast; field_simp [ne_of_gt cast_scale_pos]
  have h := exp_le_toReal_expUb (x := 10) (a := 10 * scale) (by norm_num) (by rw [h10])
    (by norm_num)
  have := (toReal_le_div_iff (u := expUb (10 * scale)) (n := 22027) (d := 1) (by norm_num)).2
    (by decide +kernel)
  push_cast at this
  linarith

-- `(e - 1) / 1 ≤ 1.7184`, from the Taylor branch (`a ≤ scale`).
example : (Real.exp 1 - 1) / 1 ≤ 17184 / 10000 := by
  have h := expm1_div_le_toReal_expm1DivUb (x := 1) (a := scale) (by norm_num)
    (by rw [toReal_scale]) (by rw [toReal_scale]; norm_num)
  have := (toReal_le_div_iff (u := expm1DivUb scale) (n := 17184) (d := 10000) (by norm_num)).2
    (by decide +kernel)
  push_cast at this
  simp only [one_ne_zero, ↓reduceIte] at h
  linarith

-- `(e ^ 2 - 1) / 2 ≤ 3.195`, from the branch dividing `expUb a - 1` by `a` (`a > scale`).
example : (Real.exp 2 - 1) / 2 ≤ 3195 / 1000 := by
  have h2 : toReal (2 * scale) = 2 := by
    unfold toReal; push_cast; field_simp [ne_of_gt cast_scale_pos]
  have h := expm1_div_le_toReal_expm1DivUb (x := 2) (a := 2 * scale) (by norm_num)
    (by rw [h2]) (by rw [h2]; norm_num)
  have := (toReal_le_div_iff (u := expm1DivUb (2 * scale)) (n := 3195) (d := 1000)
    (by norm_num)).2 (by decide +kernel)
  push_cast at this
  simp only [two_ne_zero, ↓reduceIte] at h
  linarith

-- At `x = 0` the quotient is read as `1`, and the bound is at least `1`.
example : (if (0 : ℝ) = 0 then (1 : ℝ) else (Real.exp 0 - 1) / 0) ≤ toReal (expm1DivUb 0) :=
  expm1_div_le_toReal_expm1DivUb le_rfl (by simp [toReal]) (by simp [toReal])

end MathlibExtTest.Analysis.Numerical.ScaledNatExp
