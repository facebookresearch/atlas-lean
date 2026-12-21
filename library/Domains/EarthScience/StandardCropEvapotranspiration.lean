/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs

/-!
# Standard crop evapotranspiration

The crop-coefficient rate for one crop, field and time step under standard conditions.
-/

namespace WantedExt.EarthScience

open scoped NNReal

/-- Construct the standard crop evapotranspiration rate for one crop, field and time step.
`ETo field period` is a supplied grass-reference atmospheric-demand rate in mm/day;
`Kc crop field period` is a dimensionless crop coefficient. Both are nonnegative real
representative values, constant over the step, and their shared indices prevent mixing
locations or periods. The predicates describe the physical conditions, with
`fullProduction` referring to production under the given climate and `standardCoefficient`
asserting that the supplied coefficient is intended for these standard conditions.

The constructed nonnegative rate is `Kc crop field period * ETo field period`, measured
in mm/day as water depth per unit field area per day. Either zero input gives zero output.
No reference-rate calculation or denominator restriction is required.

Sources: R. G. Allen, L. S. Pereira, D. Raes and M. Smith, _Crop Evapotranspiration:
Guidelines for Computing Crop Water Requirements_, FAO Irrigation and Drainage Paper 56,
1998, Chapter 1 (standard conditions), Chapter 5 (crop coefficient approach), and Chapter 6,
Equation 58 and Table 12:
`https://www.fao.org/4/x0490e/x0490e04.htm`,
`https://www.fao.org/4/x0490e/x0490e0a.htm`,
`https://www.fao.org/4/x0490e/x0490e0b.htm`. -/
@[expose] public noncomputable def standard_crop_evapotranspiration
    (Field Crop Period : Type*) (field : Field) (crop : Crop) (period : Period)
    (ETo : Field → Period → ℝ≥0) (Kc : Crop → Field → Period → ℝ≥0)
    (diseaseFree wellFertilized optimalSoilWater fullProduction :
      Crop → Field → Period → Prop)
    (largeField : Field → Prop)
    (standardCoefficient : Crop → Field → Period → ℝ≥0 → Prop)
    (hDiseaseFree : diseaseFree crop field period)
    (hWellFertilized : wellFertilized crop field period)
    (hLargeField : largeField field)
    (hOptimalSoilWater : optimalSoilWater crop field period)
    (hFullProduction : fullProduction crop field period)
    (hKc : standardCoefficient crop field period (Kc crop field period)) :
    { ETc : ℝ≥0 //
      ETc = Kc crop field period * ETo field period ∧
      (ETo field period = 0 → ETc = 0) ∧
      (Kc crop field period = 0 → ETc = 0) } :=
  ⟨Kc crop field period * ETo field period, rfl, fun h => by rw [h, mul_zero],
    fun h => by rw [h, zero_mul]⟩

end WantedExt.EarthScience
