/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Engineering.WaterRemovalSolidsFraction
import Mathlib.Tactic.NormNum

/-!
# Water-removal solids-fraction checks

Concrete consumers of
`PhyslibExt.Chemistry.water_removal_increases_solids_fraction_iff`: with
`S = 2`, `W = 5` and `E = 1` the solids fraction strictly increases, from
`2 / 7` to `1 / 3`; with no solids (`S = 0`) or no removal (`E = 0`) it
does not increase.
-/

namespace PhyslibExtTest.Engineering.WaterRemovalSolidsFraction

open Engineering.Process.Drying
open PhyslibExt.Chemistry

/-- Removing one unit of water from five units of water with two units of
solids strictly increases the wet-basis solids fraction. -/
example : 1 - wetBasis 5 2 < 1 - wetBasis (5 - 1) 2 :=
  (water_removal_increases_solids_fraction_iff (S := 2) (W := 5) (E := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩

/-- The strict increase determines positivity of the solids and the removal. -/
example (h : 1 - wetBasis 5 2 < 1 - wetBasis (5 - 1) 2) : 0 < (2:ℝ) ∧ 0 < (1:ℝ) :=
  (water_removal_increases_solids_fraction_iff (S := 2) (W := 5) (E := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp h

/-- With no dry solids, removing water does not increase the solids fraction. -/
example : ¬ 1 - wetBasis 5 0 < 1 - wetBasis (5 - 1) 0 := by
  have hiff := water_removal_increases_solids_fraction_iff (S := 0) (W := 5) (E := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hiff]
  simp

/-- With no water removed, the solids fraction does not increase. -/
example : ¬ 1 - wetBasis 5 2 < 1 - wetBasis (5 - 0) 2 := by
  have hiff := water_removal_increases_solids_fraction_iff (S := 2) (W := 5) (E := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hiff]
  simp

/-- The solids fraction moves from `2 / 7` to `1 / 3` in the positive case. -/
example : 1 - wetBasis (5:ℝ) 2 = 2 / 7 ∧ 1 - wetBasis (5 - 1 : ℝ) 2 = 1 / 3 := by
  unfold wetBasis
  norm_num

end PhyslibExtTest.Engineering.WaterRemovalSolidsFraction
