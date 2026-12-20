/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInversePowerOfLinearConvex

/-!
# Inverse Mellin transform of `(s - a)^{-m}`, nonnegative and for `a ≥ 0` decreasing, convex: tests

Instances with `m = 2`, `a = 0`, `σ = 1`, where `I(x) = max(-log x, 0)`, and with `a = -1`, where
only nonnegativity is asserted.
-/

@[expose] public section

open Complex Set MetaMathlibExt
open scoped ComplexOrder

/-- `(1/2πi) ∫_{1-i∞}^{1+i∞} x^{-s} s^{-2} ds` is real and nonnegative at `x = 1/2`. -/
example : 0 ≤ mellinInv 1 (fun s : ℂ => ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) (1 / 2) :=
  (mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn le_rfl one_pos).1 _ (by norm_num)

/-- For `a = 0` the transform of `s^{-2}` is decreasing and convex on `(0, ∞)`. -/
example :
    AntitoneOn (fun x : ℝ => (mellinInv 1 (fun s : ℂ => ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x).re)
        (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0)
        (fun x : ℝ => (mellinInv 1 (fun s : ℂ => ((s - ((0 : ℝ) : ℂ)) ^ 2)⁻¹) x).re) :=
  (mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn le_rfl one_pos).2 le_rfl

/-- Nonnegativity holds for a negative `a` too: here `a = -1`, `m = 3`, `σ = 0`. -/
example (x : ℝ) (hx : 0 < x) :
    0 ≤ mellinInv 0 (fun s : ℂ => ((s - ((-1 : ℝ) : ℂ)) ^ 3)⁻¹) x :=
  (mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn (by norm_num) (by norm_num)).1 x hx

#check @mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn
