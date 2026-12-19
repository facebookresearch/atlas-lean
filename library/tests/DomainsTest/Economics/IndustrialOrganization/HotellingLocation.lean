/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.HotellingLocation
import Mathlib.Tactic

open Set Economics.HotellingLocation

-- The vendor on the left can move closer and increase its demand by exactly 1/8.
example : sales (1 / 4) [3 / 4] = 1 / 2 ∧ sales (1 / 2) [3 / 4] = 5 / 8 := by
  constructor <;> rw [sales_one _ _ (by norm_num) (by norm_num)] <;> norm_num

-- The densities are uniform but co-located vendors split their customers. Sharing a site
-- away from the middle is not stable even though both firms are currently earning one half.
example : sales (2 / 3) [2 / 3] = 1 / 2 ∧ ¬Best (2 / 3) [2 / 3] := by
  constructor
  · rw [sales_one _ _ (by norm_num) (by norm_num)]; norm_num
  · intro h
    have d := h (1 / 2) (by norm_num)
    rw [sales_one _ _ (by norm_num) (by norm_num), sales_one _ _ (by norm_num) (by norm_num)] at d
    norm_num at d

example : ¬(Best (1 / 4) [1 / 2, 1 / 4] ∧ Best (1 / 2) [1 / 4, 1 / 4] ∧
    Best (1 / 4) [1 / 4, 1 / 2]) := not_three_best (by norm_num) (by norm_num) (by norm_num)
