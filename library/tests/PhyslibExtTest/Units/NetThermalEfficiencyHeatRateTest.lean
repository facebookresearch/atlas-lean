/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Units.NetThermalEfficiencyHeatRate

/-!
# Tests for the net thermal efficiency and net heat rate

A station supplied with 25 units of heat that generates 10 units of net electricity has net
thermal efficiency `2 / 5` and net heat rate `5 / 2`. Read in kilojoules, its heat rate is 9000 kJ
per net kWh, and `3600 / 9000 = 2 / 5`, not `1 / 9000`; the Btu factor rounds to 3412.
-/

open WantedExt.Physics

namespace PhyslibExtTest.Units.NetThermalEfficiencyHeatRate

-- The efficiency `10 / 25 = 2 / 5` and the heat rate `25 / 10 = 5 / 2`.
example :
    (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).1 = (2 / 5, 5 / 2) := by
  rw [(netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).2.1]
  norm_num

-- Read in kilojoules (`u = 1000`), the heat rate is 9000 kJ per net kWh: the efficiency is
-- `3600 / 9000`, and not the numerical reciprocal `1 / 9000`.
example :
    (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).1.1 = 3600 / 9000 ∧
      (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).1.1 ≠ 1 / 9000 := by
  have h := (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).2.2.1 1000
    (by norm_num)
  have h9000 : (1000 * 25 / 1000) / (1000 * 10 / 3600000 : ℝ) = 9000 := by norm_num
  rw [h9000] at h
  exact h

-- The Btu reading gives the same efficiency `2 / 5`, and its factor rounds to 3412.
example :
    (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).1.1 = 2 / 5 ∧
      round (3600000 / 1055.05585262 : ℝ) = 3412 := by
  have h := (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).2.2.2.1 1000
    (by norm_num)
  have hval : (3600000 / 1055.05585262 : ℝ) /
      ((1000 * 25 / 1055.05585262) / (1000 * 10 / 3600000)) = 2 / 5 := by norm_num
  exact ⟨h.1.trans hval,
    (netThermalEfficiencyAndHeatRate 25 10 (by norm_num) (by norm_num)).2.2.2.2⟩

end PhyslibExtTest.Units.NetThermalEfficiencyHeatRate
