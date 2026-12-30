/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import PhyslibExt.EarthScience.HadleyZeroEddyStress

/-!
# Hadley zero-eddy-stress checks

Concrete consumers of `PhyslibExt.EarthScience.HadleyZeroEddyStress`: a uniform meridional
wind without zonal wind and without eddies satisfies every hypothesis at the equator, where the
Coriolis parameter vanishes, with `f = ζ̄ = 0`, and the theorem then gives a vanishing mean
absolute vorticity; at rest, it gives a vanishing mean meridional wind.

## i. Overview

These are elaboration and non-vacuity checks, not new results. For winds that do not depend on
longitude the departures vanish, so the eddy flux and `S` are `0`, and the balance reduces to
`(f + ζ̄) * v = 0`.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Winds without eddies

## iv. References

- `PhyslibExt.EarthScience.HadleyZeroEddyStress`
-/

open MeasureTheory Real

namespace EarthScience.HadleyZeroEddyStressTest

/-! ### A. Winds without eddies -/

/-- The average over a full circle of longitude of a constant is that constant. -/
theorem avg_const (c : ℝ) : (2 * π)⁻¹ * ∫ _ in (0)..(2 * π), c = c := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- A uniform meridional wind `v = 1` without zonal wind satisfies every hypothesis at the
equator, with `a = 1` and `f = ζ̄ = 0`, the Coriolis parameter vanishing there; the mean meridional
wind is `1`, so the theorem leaves the vanishing mean absolute vorticity `f + ζ̄ = 0`. -/
example : (2 * π)⁻¹ * (∫ _ in (0)..(2 * π), (1 : ℝ)) = 0 ∨ (0 : ℝ) + 0 = 0 :=
  hadley_zero_eddy_stress 1 0 0 0 (fun _ _ => 0) (fun _ _ => 1) one_pos
    (by linarith [pi_pos]) (by linarith [pi_pos])
    (Filter.Eventually.of_forall fun _ => intervalIntegrable_const)
    (Filter.Eventually.of_forall fun _ => intervalIntegrable_const)
    (Filter.Eventually.of_forall fun _ => intervalIntegrable_const)
    (by simp only [avg_const, sub_self, mul_zero]; fun_prop)
    (by simp only [avg_const, sub_self, mul_zero, deriv_const', add_zero, zero_mul])
    (by simp only [avg_const, sub_self, mul_zero, deriv_const'])

/-- At rest the theorem gives a vanishing mean meridional wind, whatever `f` and `ζ̄` are. -/
example (f ζbar : ℝ) :
    (2 * π)⁻¹ * (∫ _ in (0)..(2 * π), (0 : ℝ)) = 0 ∨ f + ζbar = 0 :=
  hadley_zero_eddy_stress 1 0 f ζbar (fun _ _ => 0) (fun _ _ => 0) one_pos
    (by linarith [pi_pos]) (by linarith [pi_pos])
    (Filter.Eventually.of_forall fun _ => intervalIntegrable_const)
    (Filter.Eventually.of_forall fun _ => intervalIntegrable_const)
    (Filter.Eventually.of_forall fun _ => intervalIntegrable_const)
    (by simp only [avg_const, sub_self, mul_zero]; fun_prop)
    (by simp only [avg_const, sub_self, mul_zero, deriv_const'])
    (by simp only [avg_const, sub_self, mul_zero, deriv_const'])

end EarthScience.HadleyZeroEddyStressTest
