/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.HeatTransfer.CorrelationDomains
public import PhyslibExt.HeatTransfer.RadialConductionResistance
public import PhyslibExt.HeatTransfer.SteadyRadialFourier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Heat rate from a cylindrical sleeve to an ambient fluid

## i. Overview

Cauchy's mean value theorem compares the temperature profile with the logarithm of
radius. This gives the temperature drop across the sleeve without differentiating at
its boundary. The same signed heat rate crosses the outer film.

## ii. Key results

- `WantedExt.Physics.sleeveHeatRate`: the heat rate through the two resistances in series.

## iii. Table of contents

- A. Conduction and convection in series

## iv. References

- [J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook*
  (§2.3, Examples 2.4–2.6)][lienhard2024heat] (not read; unverified).
-/

public section

namespace WantedExt.Physics

open CorrelationDomains

/-! ## A. Conduction and convection in series -/

/-- Fix real radii `0 < a ≤ b`, length `L > 0`, conductivity `k > 0` and uniform outer
convection coefficient `h > 0`. The temperature profile `T` has inner value `Ti`. For
`a < b` it forms a steady radial Fourier state with signed outward heat rate `Q`.
Perfect contact and convection alone at the outside give the same rate `Q` into a fluid
at `Tinf`, using area `2πbL` and difference `T b - Tinf`. For `b = a` only this film law
at `Ti` is needed. In both cases `Q` is `Ti - Tinf` divided by the sum of the conduction
resistance `log(b/a)/(2πkL)` and the film resistance `1/(2πbLh)`. No temperature ordering
is assumed. All quantities are in SI units.

Source: [J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook* (§2.3,
Examples 2.4–2.5, equations (2.21)–(2.26), pp. 66–69, and Example 2.6 for the bare
cylinder)][lienhard2024heat] (not read; unverified). -/
theorem sleeveHeatRate {a b L k h Ti Tinf Q : ℝ} {T : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) (hk : 0 < k) (hh : 0 < h)
    (hi : T a = Ti)
    (hstate : ∀ hlt : a < b, (steadyRadialFourierState a b L k ha hlt hL hk).val T Q)
    (hfilm : Q = (convectiveHeatRate ⟨h⟩ ⟨2 * Real.pi * b * L⟩ ⟨T b - Tinf⟩).val) :
    Q = (Ti - Tinf) / (radialConductionResistance a b L k + (2 * Real.pi * b * L * h)⁻¹) := by
  have hb := ha.trans_le hab
  obtain ⟨hformula, hpos, hzero⟩ := radialConductionResistance_spec ha hab hL hk
  have hs : 0 ≤ radialConductionResistance a b L k := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact hzero.symm.le
    · exact (hpos hlt).le
  have wall : T a - T b = Q * radialConductionResistance a b L k := by
    rcases hab.eq_or_lt with rfl | hlt
    · rw [hzero, mul_zero, sub_self]
    obtain ⟨hc, hd, hQ⟩ := (steadyRadialFourierState a b L k ha hlt hL hk).property T Q
      |>.mp (hstate hlt)
    obtain ⟨r, hr, hm⟩ := exists_ratio_deriv_eq_ratio_slope T hlt hc hd Real.log
      (fun x hx => (Real.continuousAt_log (ha.trans_le hx.1).ne').continuousWithinAt)
      (fun x hx => (Real.differentiableAt_log (ha.trans hx.1).ne').differentiableWithinAt)
    rw [Real.deriv_log, ← div_eq_mul_inv, eq_div_iff (ha.trans hr.1).ne'] at hm
    rw [← neg_sub (T b) (T a), ← hm, hQ r hr, hformula, Real.log_div hb.ne' ha.ne']
    field_simp
  have film : T b - Tinf = Q * (2 * Real.pi * b * L * h)⁻¹ := by
    change Q = h * (2 * Real.pi * b * L) * (T b - Tinf) at hfilm
    rw [hfilm]
    field_simp
  have hf : 0 < (2 * Real.pi * b * L * h)⁻¹ := by positivity
  apply (eq_div_iff (add_pos_of_nonneg_of_pos hs hf).ne').mpr
  rw [mul_add, ← wall, ← film, sub_add_sub_cancel, hi]

end WantedExt.Physics
