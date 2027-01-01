/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.GaussianPeriod

/-!
For order two and period four the error mass is one. The two
tail terms then sum to one half, regardless of the shift.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory
open scoped Real

example (x : ℝ) :
    (∫ z, upper 2 ((z - x) / 4) - saw ((z - x) / 4) ∂gaussianReal 0 1) ≤
      (√(2 * π))⁻¹ + 1 / 2 := by
  convert gaussian_error (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 4) x using 1
  norm_num

end BerryEsseen.VanBeek
