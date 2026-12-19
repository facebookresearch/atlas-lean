/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Adsorption.IsostericEnthalpy

/-!
# Fixed-loading enthalpy checks

The physical examples use positive gas constant, temperatures, and pressures. The final check
uses coincident temperatures only to distinguish totalized division from a physical estimate.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.IsostericEnthalpy

-- Exothermic van 't Hoff law: R = 2, ΔH = -12, and a non-unit pressure prefactor.
private theorem exponential_at_three :
    isostericEnthalpy 2 (fun t => 3 * Real.exp (-12 / (2 * t))) 3 = -12 :=
  isostericEnthalpy_vantHoff (p₀ := 3) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => rfl)

-- For p(T) = T the derivative is nonzero: changing units by 1000 must not change the heat.
private theorem scaled_heat_at_three : isostericHeat 2 (fun t => 1000 * t) 3 = 6 := by
  calc
    isostericHeat 2 (fun t => 1000 * t) 3 = isostericHeat 2 id 3 :=
      isostericHeat_const_mul 2 (p := id) (by norm_num) (by norm_num) (by norm_num [id])
        differentiableAt_id
    _ = 6 := by
      rw [isostericHeat_eq_pressure_deriv 2 (p := id) (by norm_num) (by norm_num [id])
        (hasDerivAt_id _)]
      norm_num

-- Directly from the two measurements, without invoking either van 't Hoff theorem.
private theorem two_isotherms :
    secantIsostericEnthalpy 2 2 6 (3 * Real.exp (-3)) (3 * Real.exp (-1)) = -12 := by
  rw [secantIsostericEnthalpy_const_mul 2 2 6 (by norm_num : (0 : ℝ) < 3) (Real.exp_pos _)
    (Real.exp_pos _)]
  norm_num [secantIsostericEnthalpy, Real.log_exp]

-- Reversing those measurements preserves the enthalpy; the heat has the opposite sign.
private theorem reversed_secant_heat :
    secantIsostericHeat 2 6 2 (3 * Real.exp (-1)) (3 * Real.exp (-3)) = 12 := by
  rw [secantIsostericHeat, secantIsostericEnthalpy_swap, two_isotherms]
  norm_num

-- Reading the same isotherms from high temperature to low also recovers the signed enthalpy.
private theorem reversed_isotherms :
    secantIsostericEnthalpy 2 6 2 (3 * Real.exp (-12 / (2 * 6)))
      (3 * Real.exp (-12 / (2 * 2))) = -12 :=
  secantIsostericEnthalpy_vantHoff (p := fun t => 3 * Real.exp (-12 / (2 * t))) (p₀ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => rfl)

-- At coincident temperatures the total expression yields zero, not a measured heat.
private theorem coincident_temperatures : secantIsostericHeat 2 3 3 1 2 = 0 := by
  simp [secantIsostericHeat, secantIsostericEnthalpy]

end Domains.Chemistry.Adsorption.IsostericEnthalpy
