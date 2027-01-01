/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq

/-! Tests for `MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq`. -/

namespace RectangleIntegralMulInvSubSqTest

#check @RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq

/-- For `ψ(s) = s` the integral of `s / s²` around the square `[-1,1] × [-1,1]` is `2πi`. -/
example : (RectilinearRectangle.ofBounds (-1) 1 (-1) 1).boundaryIntegral
    (fun s : ℂ => s * ((s - 0) ^ 2)⁻¹) = 2 * Real.pi * Complex.I * deriv (fun s : ℂ => s) 0 :=
  RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq (by simp) (by simp) (by simp)
    (by simp) isOpen_univ (Set.subset_univ _) differentiableOn_id

/-- Apply the formula with `n = 2` to `s² / (s - 0)³`, which has a simple pole at zero. -/
example : (RectilinearRectangle.ofBounds (-1) 1 (-1) 1).boundaryIntegral
    (fun s : ℂ => s ^ 2 / (s - 0) ^ 3) =
    2 * Real.pi * Complex.I * iteratedDeriv 2 (fun s : ℂ => s ^ 2) 0 / (Nat.factorial 2 : ℂ) :=
  RectilinearRectangle.boundaryIntegral_ofBounds_div_sub_pow (by simp) (by simp) (by simp)
    (by simp) isOpen_univ (Set.subset_univ _) (by fun_prop) 2

end RectangleIntegralMulInvSubSqTest
