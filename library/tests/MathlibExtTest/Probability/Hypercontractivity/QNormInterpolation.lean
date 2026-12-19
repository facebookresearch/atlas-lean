/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.QNormInterpolation

open BooleanCube StatMech.Probability

/-! ### Comparing uniform `L^p` norms -/

/-- `‖g‖₁ ≤ ‖g‖₂` on `{-1, 1}³`. -/
example (g : BoolCube 3 → ℝ) : bnt_qnorm 1 g ≤ bnt_qnorm 2 g :=
  bnt_qnorm_one_le_two g

/-- The interpolation bound and `‖g‖₁ ≤ ‖g‖₂` together give `‖g‖_{3/2} ≤ ‖g‖₂`. -/
example (g : BoolCube 3 → ℝ) : bnt_qnorm (3 / 2) g ^ 2 ≤ bnt_qnorm 2 g ^ 2 := by
  have h0 := bnt_qnorm_nonneg 1 g
  have h2 := bnt_qnorm_nonneg 2 g
  calc bnt_qnorm (3 / 2) g ^ 2
      ≤ bnt_qnorm 1 g ^ ((2 : ℝ) / 3) * bnt_qnorm 2 g ^ ((4 : ℝ) / 3) :=
        bnt_qnorm_three_halves_sq_le g
    _ ≤ bnt_qnorm 2 g ^ ((2 : ℝ) / 3) * bnt_qnorm 2 g ^ ((4 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h0 (bnt_qnorm_one_le_two g) (by norm_num)) (Real.rpow_nonneg h2 _)
    _ = bnt_qnorm 2 g ^ 2 := by
        rw [← Real.rpow_add' h2 (by norm_num), show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num,
          Real.rpow_two]
