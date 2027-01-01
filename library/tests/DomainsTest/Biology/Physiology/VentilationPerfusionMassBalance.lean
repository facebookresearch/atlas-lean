/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.VentilationPerfusionMassBalance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for ventilation–perfusion mass balance -/

namespace DomainsTest.Biology.Physiology.VentilationPerfusionMassBalance

open WantedExt.Biology.BloodOxygenContentWanted
open WantedExt.Biology.VentilationPerfusionMassBalanceWanted

-- Half saturation gives one unit of bound oxygen and two dissolved. Scaling both flows
-- changes the flux but leaves the ventilation–perfusion ratio at 3/2.
example (q : ℝ) (hq : 0 < q) :
    (3 * q) * 4 = 3 * (2 * q) * 2 ∧ (3 * q) / (2 * q) = 3 / 2 := by
  have balance : (3 * q) * (6 - 2) = 3 * (2 * q) * (3 - 1) ∧
      (3 * q) / (2 * q) = 3 * (3 - 1) / (6 - 2) := by
    apply ventilation_perfusion_mass_balance (K := 1) (Hb := 2) (S := 1 / 2) (α := 1)
      (VO2 := 4 * q) (mul_pos (by norm_num) hq) (mul_pos (by norm_num) hq) <;>
      norm_num [Set.mem_Ioo, Set.mem_Icc, bloodOxygenContent] <;> ring
  norm_num at balance
  exact balance

end DomainsTest.Biology.Physiology.VentilationPerfusionMassBalance
