/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.PeriodicInterpolation

/-!
The midpoint of the grid of denominator two tests the self-paired
frequency. On the grid of denominator three we also test the two
distinct interior values and the common derivative at the jump.
-/

namespace BerryEsseen.VanBeek

example : upper 2 (1 / 2) = 0 ∧ lower 2 (1 / 2) = 0 ∧
    HasDerivAt (upper 2) 1 (1 / 2) ∧ HasDerivAt (lower 2) 1 (1 / 2) := by
  have h : 1 < 2 := by decide
  exact ⟨by simpa using upper_node (by decide) h,
    by simpa using lower_node (by decide) h,
    by simpa using upper_deriv_node h, by simpa using lower_deriv_node h⟩

example : upper 3 (1 / 3) = -(1 / 6) ∧ lower 3 (2 / 3) = 1 / 6 := by
  constructor
  · convert upper_node (by decide : 0 < 1) (by decide : 1 < 3) using 1 <;> norm_num
  · convert lower_node (by decide : 0 < 2) (by decide : 2 < 3) using 1; norm_num

example : upper 3 0 - lower 3 0 = 1 ∧
    HasDerivAt (upper 3) (-2) 0 ∧ HasDerivAt (lower 3) (-2) 0 := by
  have h : 0 < 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [upper_zero h, lower_zero h]
    norm_num
  · convert upper_deriv_node h using 1 <;> norm_num
  · convert lower_deriv_node h using 1 <;> norm_num

end BerryEsseen.VanBeek
