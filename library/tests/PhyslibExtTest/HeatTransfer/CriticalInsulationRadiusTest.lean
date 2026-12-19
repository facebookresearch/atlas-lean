/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.HeatTransfer.CriticalInsulationRadius
import Mathlib.Tactic.NormNum

/-!
# Tests for `PhyslibExt.HeatTransfer.CriticalInsulationRadius`

With inner radius `1`, conductivity `2` and film coefficient `1`, the critical radius is `2`, so
thickening the insulation from radius `1` to radius `2` increases the heat loss.
-/

namespace PhyslibExtTest.HeatTransfer.CriticalInsulationRadiusTest

open PhyslibExt.HeatTransfer.CriticalInsulationRadius Real

example : (1 - 0) / (log (1 / 1) / (2 * π * 2 * 1) + 1 / (2 * π * 1 * 1 * 1)) <
    (1 - 0) / (log (2 / 1) / (2 * π * 2 * 1) + 1 / (2 * π * 2 * 1 * 1)) :=
  ((criticalInsulationRadius (a := 1) (L := 1) (k := 2) (h := 1) (Ti := 1) (Tinf := 0) one_pos
    one_pos two_pos one_pos zero_lt_one).1 (by norm_num)).1 ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

#print axioms criticalInsulationRadius

end PhyslibExtTest.HeatTransfer.CriticalInsulationRadiusTest
