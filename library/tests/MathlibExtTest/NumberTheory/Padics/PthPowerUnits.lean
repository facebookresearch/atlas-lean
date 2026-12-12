/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.PthPowerUnits
import Mathlib.NumberTheory.Padics.PadicIntegers

-- `10` is a cube in `ℚ_[3]`, since `10 ≡ 1 ^ 3` modulo `9` (Conrad's Example 4.3).
example : ∃ v : ℚ_[3], v ^ 3 = 10 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hunit : IsUnit (10 : ℤ_[3]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have h' : ‖((10 : ℕ) : ℤ_[3])‖ < 1 := by exact_mod_cast h
    rw [PadicInt.norm_natCast_lt_one_iff] at h'
    norm_num at h'
  obtain ⟨v, hv⟩ :=
    (PadicInt.exists_pow_eq_iff_exists_sq_dvd_sub_pow (by norm_num) hunit.unit).2
      ⟨1, 1, by rw [IsUnit.unit_spec]; norm_num⟩
  refine ⟨v, ?_⟩
  rw [hv, IsUnit.unit_spec]
  exact_mod_cast PadicInt.coe_natCast (p := 3) 10
