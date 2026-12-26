/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.PeriodMass

/-!
Test the exact mass at a shifted period of length three. Integration
against the unit point mass at zero keeps the upper value at the jump.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory

example (b x : ℝ) :
    (∫ z in b..b + 3, upper 2 ((z - x) / 3) - saw ((z - x) / 3)) = 3 / 4 := by
  rw [error_integral 2 (by norm_num)]
  norm_num

example (N : ℕ) (hN : 0 < N) :
    (∫ z, upper N z - saw z ∂Measure.dirac (0 : ℝ)) = 0 := by
  simp [upper_zero hN, saw]

end BerryEsseen.VanBeek
