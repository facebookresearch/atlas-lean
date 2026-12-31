/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Freshwater transport by Atlantic overturning

The two vertical profiles describe the overturning contribution across a zonal section.
-/

open MeasureTheory

namespace EarthScience

/-- **Northward freshwater transport by Atlantic overturning.** At each height `z`, `v z`
integrates northward velocity across the Atlantic and `S z` is the zonal mean salinity in
psu. Height increases from the seabed `bottom` to the sea surface `top`, with `bottom ≤ top`.
Both `v` and the product `z ↦ v z * S z` are integrable over this interval. The Atlantic is closed
to the north in this model, so the net volume transport `∫ v dz` vanishes. The proof arguments
restrict the inputs to this setting even though the integral expression is total in Lean.

The reference salinity is fixed at 35 psu. The overturning contribution is `−(∫ v(z) S(z) dz) / 35`.
With `v` in m²/s and heights in metres, the result is in m³/s (1 Sv = 10⁶ m³/s).
Positive values mean northward transport. At the southern boundary, a negative value means
that overturning exports freshwater from the Atlantic.

Source: [S. Rahmstorf, *On the freshwater forcing and transport of the Atlantic thermohaline
circulation* (§1, p. 799, §2, pp. 801–802, §4, p. 807, (7) and the following paragraph,
and §5, p. 809)][rahmstorf1996freshwater]. -/
@[expose] public noncomputable def atlanticOverturningFreshwaterTransport
    (bottom top : ℝ) (v S : ℝ → ℝ) (_h : bottom ≤ top)
    (_hv : IntervalIntegrable v volume bottom top)
    (_hvS : IntervalIntegrable (fun z => v z * S z) volume bottom top)
    (_hzero : (∫ z in bottom..top, v z) = 0) : ℝ :=
  -(1 / 35) * (∫ z in bottom..top, v z * S z)

end EarthScience
