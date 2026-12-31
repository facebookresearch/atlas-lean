/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.RankineEfficiency
import Mathlib.Tactic.NormNum

/-!
# Checks for the ideal Rankine cycle

The first example keeps the pump input nonzero. The second sets the boiler heat to zero
and leaves the signs of the other transfers unrestricted.
-/

namespace Domains.Chemistry.Thermodynamics.RankineCycle

example : ((7 : ℝ) - 2) / 8 = 5 / 8 := by
  have cycle := efficiency_from_enthalpies 1 3 11 4 2 8 7 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc
    ((7 : ℝ) - 2) / 8 = 1 - (4 - 1) / (11 - 3) := (cycle.2.2 (by norm_num)).2
    _ = 5 / 8 := by norm_num

example (h₁ h₂ h₄ : ℝ) : (h₂ - h₄) - (h₂ - h₁) = 0 - (h₄ - h₁) :=
  (efficiency_from_enthalpies h₁ h₂ h₂ h₄ (h₂ - h₁) 0 (h₂ - h₄) (h₄ - h₁)
    rfl (sub_self h₂).symm rfl rfl).2.1

end Domains.Chemistry.Thermodynamics.RankineCycle
