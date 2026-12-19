/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SymmetricNodalProduct

open Finset
open scoped Real Nat

-- `∏_{|j| ≤ 2} (z - j) = z (z² - 1) (z² - 4)`.
example (z : ℂ) : ∏ j ∈ Ioo (-((2 : ℕ) + 1 : ℤ)) ((2 : ℕ) + 1), (z - j) =
    z * ((z ^ 2 - 1) * (z ^ 2 - 4)) := by
  rw [SymmetricNodalProduct.prod_Ioo_sub_eq]
  simp only [prod_range_succ, prod_range_zero]
  push_cast
  ring

-- The sine bound at `S = 3` and `t = 1/2`.
example : (3 ! : ℝ) ^ 2 * |Real.sin (π * (1 / 2))| ≤
    π * |1 / 2| * ∏ j ∈ range 3, |(1 / 2 : ℝ) ^ 2 - ((j : ℝ) + 1) ^ 2| :=
  SymmetricNodalProduct.factorial_sq_mul_abs_sin_le (by norm_num [abs_of_pos])

-- `2 ≤ sh(π)/π`, from `∏_{j = 1}^{1} (j² + 1) ≤ 1!² sh(π)/π`.
example : 2 ≤ Real.sinh π / π := by
  have h := SymmetricNodalProduct.prod_sq_add_one_le 1
  norm_num at h
  linarith

-- At `z = 3/2`, on the boundary of the disc `‖z - 1‖ ≤ 1/2`, where `‖z‖ ‖z² - 1‖ = 15/8`.
example : ‖((3 / 2 : ℝ) : ℂ)‖ * ‖((3 / 2 : ℝ) : ℂ) ^ 2 - 1‖ ≤ 2 :=
  SymmetricNodalProduct.norm_mul_norm_sq_sub_one_le (by
    rw [show ((3 / 2 : ℝ) : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num [Real.norm_eq_abs])

-- At the centre of the disc `‖z - 1‖ ≤ 1/2`.
example : ‖(1 : ℂ) ^ 2 - ((3 : ℝ) : ℂ) ^ 2‖ ≤ 3 ^ 2 + 1 :=
  SymmetricNodalProduct.norm_sq_sub_sq_le (by simp) (by norm_num)

-- At the boundary `c = 2` of the hypothesis `2 ≤ c`.
example : ‖(1 : ℂ) ^ 2 - ((2 : ℝ) : ℂ) ^ 2‖ ≤ 2 ^ 2 + 1 :=
  SymmetricNodalProduct.norm_sq_sub_sq_le (by simp) le_rfl

-- One affine factor, at `l = 1/4`.
example : min (1 : ℝ) 3 ≤ (1 - 1 / 4) * 1 + 1 / 4 * 3 := by
  simpa using SymmetricNodalProduct.min_prod_le_prod_affine (range 1)
    (a := fun _ => (1 : ℝ)) (b := fun _ => 3) (by simp) (by simp) (l := 1 / 4)
    (by norm_num) (by norm_num)
