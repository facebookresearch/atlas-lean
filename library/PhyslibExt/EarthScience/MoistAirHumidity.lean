/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.IdealGasAdiabatic
public import PhyslibExt.Engineering.HumidityRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturation mixing ratio, specific humidity, and virtual temperature

Moist-air mass ratios and the dry-air temperature at the same density and pressure.

## i. Overview

Water-vapour mixing ratio is vapour mass per dry-air mass; specific humidity is vapour mass
per total mass. Ideal-gas component densities at the same temperature give the exact pressure
formulas. Set the vapour pressure to the saturation pressure for the saturation ratios.

## ii. Key results

* `EarthScience.MoistAir.humidityAndVirtualTemperature`: the two mass-ratio formulas and
  the ideal-gas density comparison for the virtual temperature.
* `EarthScience.MoistAir.saturationRatios_eq`: the two exact pressure formulas at saturation.

## iii. Table of contents

* A. Humidity and virtual temperature
* B. Saturation ratios

## iv. References

R. Stull, *Practical Meteorology*, §4.1, Table 4-2a, Eqs. (4.3)–(4.10).
J. M. Wallace and P. V. Hobbs, *Atmospheric Science*, 2nd ed.,
[Chapter 3](https://gibbs.science/teaching/efd/handouts/wallace_hobbs_ch3.pdf), §3.1.1,
Eqs. (3.15)–(3.16), and §3.5.1, Exercise 3.7.
-/

@[expose] public section

set_option autoImplicit false

namespace EarthScience.MoistAir

open Engineering.HumidityRatio (humidityRatio vaporMass_eq_humidityRatio_mul)

/-! ## A. Humidity and virtual temperature -/

/-- **Specific humidity.** For dry-air and vapour densities `ρd` and `ρv` in the same volume,
`ρv / (ρd + ρv)` is vapour mass per unit total mass. Source: Stull, *Practical Meteorology*,
§4.1, Eq. (4.6). The formula uses Lean's total division outside its physical domain. -/
noncomputable def specificHumidity (ρd ρv : ℝ) : ℝ := ρv / (ρd + ρv)

/-- **Virtual temperature of moist air.** For absolute temperature `T`, molecular-weight
ratio `ε = Rd / Rv`, and water-vapour mixing ratio `r`, use `T * (1 + r / ε) / (1 + r)`.
Wallace and Hobbs, *Atmospheric Science*, 2nd ed., §3.5.1, Exercise 3.7, gives this exact
mixing-ratio form before approximation. The formula uses total division. -/
noncomputable def virtualTemperature (T ε r : ℝ) : ℝ := T * (1 + r / ε) / (1 + r)

/-- **Mixing ratio, specific humidity, and virtual temperature from partial pressures.** Let the
specific gas constants `Rd`, `Rv` and absolute temperature `T` be positive; let `ε = Rd / Rv < 1`
and let `0 ≤ e < p` with positive total pressure `p`. With ideal-gas partial densities `ρd` and
`ρv`, the mixing ratio is `ε * e / (p - e)` and the specific humidity is both `r / (1 + r)` and
`ε * e / (p - (1 - ε) * e)`. The virtual temperature is positive and the dry-air density at that
temperature and pressure `p` equals `ρd + ρv`.

`_hP` records the physical condition `p > 0`, which also follows from `0 ≤ e < p`; `_hε`
records `ε < 1` for water vapour and dry air, though the exact formulas need only `ε > 0`.
Stull, *Practical Meteorology*, §4.1, Table 4-2a, Eqs. (4.4) and (4.7), gives the exact
pressure formulas. Wallace and Hobbs give `q = r / (1 + r)` in *Atmospheric Science*,
2nd ed., §3.5.1(a), p. 80. Their §3.1.1, Eqs. (3.15)–(3.16), gives the density comparison,
and Exercise 3.7 gives the exact mixing-ratio form of `Tv`. The positivity of `Tv` is
derived here. -/
theorem humidityAndVirtualTemperature {Rd Rv T p e : ℝ}
    (hRd : 0 < Rd) (hRv : 0 < Rv) (hT : 0 < T) (_hP : 0 < p)
    (he : 0 ≤ e) (hep : e < p) (_hε : Rd / Rv < 1) :
    let ε := Rd / Rv
    let ρd := (p - e) / (Rd * T)
    let ρv := e / (Rv * T)
    let r := humidityRatio ρv ρd
    let q := specificHumidity ρd ρv
    let Tv := virtualTemperature T ε r
    r = ε * e / (p - e) ∧ q = r / (1 + r) ∧
      q = ε * e / (p - (1 - ε) * e) ∧ 0 < Tv ∧ ρd + ρv = p / (Rd * Tv) := by
  intro ε ρd ρv r q Tv
  have hDryPressure : 0 < p - e := sub_pos.mpr hep
  have hd : 0 < ρd := div_pos hDryPressure (mul_pos hRd hT)
  have hv : 0 ≤ ρv := div_nonneg he (mul_pos hRv hT).le
  have hRatio : 0 ≤ r := div_nonneg hv hd.le
  have h1r : 0 < 1 + r := by positivity
  have hεPos : 0 < ε := div_pos hRd hRv
  have hDen : 0 < p - (1 - ε) * e := by
    rw [show p - (1 - ε) * e = (p - e) + ε * e by ring]
    exact add_pos_of_pos_of_nonneg hDryPressure (mul_nonneg hεPos.le he)
  have hr : r = ε * e / (p - e) := by
    dsimp only [r, ε, ρd, ρv, humidityRatio]
    field_simp [hRd.ne', hRv.ne', hT.ne', hDryPressure.ne']
  have hm : ρv = r * ρd := vaporMass_eq_humidityRatio_mul hd
  have hq : q = r / (1 + r) := by
    dsimp only [q, specificHumidity]
    rw [hm, show ρd + r * ρd = (1 + r) * ρd by ring]
    field_simp [hd.ne', h1r.ne']
  have hq' : q = ε * e / (p - (1 - ε) * e) := by
    rw [hq, hr]
    have h : 1 + ε * e / (p - e) ≠ 0 := by rw [← hr]; exact h1r.ne'
    apply (div_eq_div_iff h hDen.ne').2
    field_simp [hDryPressure.ne']
    ring
  have hTv : 0 < Tv := div_pos (mul_pos hT (by positivity)) h1r
  have hdP : ρd * (Rd * T) = p - e := div_mul_cancel₀ _ (mul_pos hRd hT).ne'
  have hvP : ρv * (Rv * T) = e := div_mul_cancel₀ _ (mul_pos hRv hT).ne'
  have hRvEq : Rv = Rd / ε := by
    dsimp only [ε]
    field_simp [hRd.ne', hRv.ne']
  have hpTv : p = (ρd + ρv) * Rd * Tv := by
    calc
      p = ρd * (Rd * T) + ρv * (Rv * T) := by rw [hdP, hvP, sub_add_cancel]
      _ = (ρd * (1 + r)) * Rd * Tv := by
        rw [hm, hRvEq]
        dsimp only [Tv, virtualTemperature]
        field_simp [hεPos.ne', h1r.ne']
      _ = (ρd + ρv) * Rd * Tv := by rw [hm]; ring
  exact ⟨hr, hq, hq', hTv, idealGas_density hRd hTv hpTv⟩

/-! ## B. Saturation ratios -/

/-- **Saturation mixing ratio.** Evaluate the common vapour-to-dry-air mass ratio at the
ideal-gas densities for saturation pressure `es T`, temperature `T`, and total pressure `p`.
Source: Stull, *Practical Meteorology*, §4.1, Eq. (4.5). Division is total; use the physical
pressure domain in `saturationRatios_eq`. -/
noncomputable def saturationMixingRatio (es : ℝ → ℝ) (Rd Rv T p : ℝ) : ℝ :=
  humidityRatio (es T / (Rv * T)) ((p - es T) / (Rd * T))

/-- **Saturation specific humidity.** Evaluate the vapour-to-total-mass ratio at the ideal-gas
component densities for saturation pressure `es T`. Source: Stull, *Practical Meteorology*,
§4.1, Eq. (4.8). Division is total; use the physical pressure domain in `saturationRatios_eq`. -/
noncomputable def saturationSpecificHumidity (es : ℝ → ℝ) (Rd Rv T p : ℝ) : ℝ :=
  specificHumidity ((p - es T) / (Rd * T)) (es T / (Rv * T))

/-- **Exact saturation humidity formulas.** With positive gas constants and absolute temperature,
`ε = Rd / Rv < 1`, and `0 < es T < p`, the saturation mixing ratio is `ε * es T / (p - es T)`
and the saturation specific humidity is `ε * es T / (p - (1 - ε) * es T)`. The premise `_hMono`
records that the saturation pressure increases strictly on positive temperatures; only its
value at `T` enters these formulas. Source: Stull, *Practical Meteorology*, §4.1, Eqs. (4.5)
and (4.8), using the exact rather than the dilute approximation. -/
theorem saturationRatios_eq (es : ℝ → ℝ) (_hMono : StrictMonoOn es (Set.Ioi 0))
    {Rd Rv T p : ℝ} (hRd : 0 < Rd) (hRv : 0 < Rv) (hT : 0 < T)
    (hε : Rd / Rv < 1) (hes : 0 < es T) (hp : es T < p) :
    saturationMixingRatio es Rd Rv T p = (Rd / Rv) * es T / (p - es T) ∧
      saturationSpecificHumidity es Rd Rv T p = (Rd / Rv) * es T / (p - (1 - Rd / Rv) * es T) := by
  have h := humidityAndVirtualTemperature hRd hRv hT (hes.trans hp) hes.le hp hε
  exact ⟨h.1, h.2.2.1⟩

end EarthScience.MoistAir
