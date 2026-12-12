/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormCapVolumesSummed

/-!
# Summing the cap volumes of a reduced form: API checks
-/

@[expose] public section

open MetaMathlibExt Real

/-- The quarter-ellipse area `∫_0^1 √(1 - u²) = π/4`. -/
example : ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) = π / 4 := integral_sqrt_one_sub_sq_zero_one

/-- The bound for `D = 4` at `y = 4`: only `n = 1` contributes, `(4/3) 3^{3/2}`. -/
example :
    ∑' k : ℕ, 4 / 3 * √(max (4 - 4 * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 ≤
      π * 4 ^ 2 / (2 * √4) - 2 / 3 * √4 ^ 3 + √4 * 4 / 8 :=
  tsum_four_thirds_sqrt_max_pow_three_le (by norm_num) (by norm_num)

#check @tsum_four_thirds_sqrt_max_pow_three_le
