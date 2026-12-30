/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.BloodOxygenContent
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Ventilation–perfusion mass balance

For a single steady-state lung compartment, the oxygen balance is stated both as an equality
of fluxes and as a formula for the ratio of alveolar ventilation to perfusion.

## References

* [J. B. West, *Respiratory Physiology: The Essentials* (9th ed., ch. 5)][west2012respiratory].
* [J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*
  (2nd ed., ch. 14)][keener2009systems].
-/

@[expose] public section

namespace WantedExt.Biology.VentilationPerfusionMassBalanceWanted

open Set

-- The physiological hypotheses are part of the public statement; not all enter the algebra.
set_option linter.unusedVariables false in
/-- The ventilation–perfusion mass-balance equation for a steady-state homogeneous lung
compartment: equating net alveolar oxygen removal from ventilated air to net oxygen uptake
into pulmonary capillary blood. With steady alveolar ventilation `VA > 0` (at BTPS, a single
value encoding equal inspired and expired alveolar ventilation) and pulmonary capillary
perfusion `Q > 0`, inspired oxygen partial pressure `PI > 0` (mmHg), alveolar oxygen partial
pressure `PA ∈ (0, PI)` (mmHg), mixed-venous blood oxygen content `Cv ≥ 0`, end-capillary
blood oxygen content `Cc > Cv` evaluated at `PA` via
`WantedExt.Biology.BloodOxygenContentWanted.bloodOxygenContent` under complete
end-capillary equilibration (so `Cc = bloodOxygenContent K Hb S α PA` with oxygen-binding
capacity `K > 0`, hemoglobin concentration `Hb ≥ 0`, saturation `S ∈ [0, 1]` and solubility
`α > 0`, the domains of the cited content equation), unit-conversion constant `κ > 0`
relating STPD gas uptake to BTPS partial-pressure-times-ventilation (commonly
`κ = 863` mmHg for blood content in mL/mL; `bloodOxygenContent` is in mL O₂ per dL of
blood), and steady-state oxygen uptake rate `VO2` with gas-side balance
`hgas : VA * (PI - PA) = κ * VO2` (net alveolar O2 removal from ventilated air, STPD via
`κ`) and blood-side Fick balance `hblood : VO2 = Q * (Cc - Cv)` (net O2 uptake into
capillary blood), the two fluxes are equal in steady state and
`VA * (PI - PA) = κ * Q * (Cc - Cv)`, equivalently
`VA / Q = κ * (Cc - Cv) / (PI - PA)`.

Variable mapping to the physiology literature: `VA` is `V̇_A`, `Q` is `Q̇`, `PI` is
`P_{I O₂}`, `PA` is `P_{A O₂}`, `Cv` is `C_{v̄ O₂}`, `Cc` is `C_{c' O₂}`, `VO2` is `V̇_O₂`
and `κ` is the conversion constant.

Sources: J. B. West, Respiratory Physiology: The Essentials, 9th ed., Lippincott Williams &
Wilkins (2012), Chapter 5 (ventilation–perfusion equation and steady-state gas mass balance);
J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed., Springer
(2009), Chapter 14 (ventilation–perfusion ratio),
https://doi.org/10.1007/978-0-387-79388-7. End-capillary content via the oxygen content of
blood. -/
@[nolint unusedArguments]
public theorem ventilation_perfusion_mass_balance
    {VA Q PI PA Cv Cc K Hb S α κ VO2 : ℝ}
    (hVA : 0 < VA) (hQ : 0 < Q)
    (hPI : 0 < PI) (hPA : PA ∈ Ioo (0 : ℝ) PI)
    (hCv : 0 ≤ Cv)
    (hK : 0 < K) (hα : 0 < α)
    (hHb : 0 ≤ Hb) (hS : S ∈ Icc (0 : ℝ) 1)
    (hCc : Cc = WantedExt.Biology.BloodOxygenContentWanted.bloodOxygenContent K Hb S α PA)
    (hCc_gt : Cv < Cc)
    (hκ : 0 < κ)
    (hgas : VA * (PI - PA) = κ * VO2)
    (hblood : VO2 = Q * (Cc - Cv)) :
    VA * (PI - PA) = κ * Q * (Cc - Cv) ∧
    VA / Q = κ * (Cc - Cv) / (PI - PA) := by
  have hflux : VA * (PI - PA) = κ * Q * (Cc - Cv) := by
    rw [hgas, hblood, mul_assoc]
  refine ⟨hflux, (div_eq_div_iff hQ.ne' (sub_ne_zero.mpr hPA.2.ne')).2 ?_⟩
  exact hflux.trans (mul_right_comm κ Q (Cc - Cv))

end WantedExt.Biology.VentilationPerfusionMassBalanceWanted
