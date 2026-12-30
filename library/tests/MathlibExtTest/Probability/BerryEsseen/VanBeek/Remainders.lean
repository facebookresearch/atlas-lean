/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Remainders

/-!
Test a purely imaginary argument outside the unit disk, the
origin for the Gaussian remainder, and the cosine bound at the
transition between its two polynomial estimates.
-/

namespace BerryEsseen.VanBeek

example :
    ‖Complex.exp (2 * Complex.I) - 1 - 2 * Complex.I - (2 * Complex.I) ^ 2 / 2‖ ≤
      (2 : ℝ) ^ 3 / 6 := by
  simpa using exp_cubic (z := 2 * Complex.I) (by simp)

example : ‖Complex.exp 0 - 1‖ ≤ 0 := by
  simpa only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
    add_zero, zero_pow (by decide : 4 ≠ 0)] using gaussian_quartic 0

example : Real.cos (12 / 5) ≤ 1 - (12 / 5 : ℝ) ^ 2 / 2 + (12 / 5 : ℝ) ^ 3 / 10 := by
  simpa [abs_of_pos (by norm_num : (0 : ℝ) < 12 / 5)] using cos_cubic (12 / 5)

end BerryEsseen.VanBeek
