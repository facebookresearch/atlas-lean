/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the Poiseuille series law

Concrete pressure and flow measurements for tubes of distinct radii.

## i. Overview

Unit length and viscosity `π / 8` normalize the narrow tube's resistance to one.
The independently specified driving gradient, inlet gauge and two radii distinguish signed
flow, linear pressure drop and quadratic power.

## ii. Key results

The two-tube chain has resistance `17/16`. Its middle and terminal pressures recover both
individual drops. A negative-flow consumer rejects the unsigned drop convention.

## iii. Table of contents

- A. Physical tubes and disk-integrated flow
- B. Ordered junctions, power, reversal and boundary cases

## iv. References

- OpenStax, *University Physics Volume 1*, §14.7, equations 14.18–14.19.
-/

namespace PoiseuilleSeriesTest

open FlowCoordinateBernoulli FluidDynamics.Hydraulics.PoiseuilleSeries

/-! ## A. Physical tubes and disk-integrated flow -/

/-- A unit-length reference tube of radius `r` and dynamic viscosity `π / 8`. -/
private noncomputable def tube (r : ℝ) (hr : 0 < r) : Tube :=
  ⟨Real.pi / 8, 1, r, div_pos Real.pi_pos (by norm_num), zero_lt_one, hr⟩

/-- The radius-one tube comes first, the radius-two tube second. -/
private noncomputable def pair : Fin 2 → Tube := ![tube 1 (by norm_num), tube 2 (by norm_num)]

-- Without choosing the gradient from the target rate, the actual disk integral is negative
-- while the downstream pressure is higher. The inlet gauge is not zero.
private lemma measured_reverse :
    pipeFlowRate (-3) (Real.pi / 8) 1 7 = -3 ∧
    pipePoiseuillePressure 11 (-3) (crossSectionPoint 1 0) = 14 := by
  constructor
  · rw [pipeFlowRate_eq (div_pos Real.pi_pos (by norm_num)) zero_lt_one]
    field_simp [Real.pi_ne_zero]
  · norm_num [pipePoiseuillePressure, crossSectionPoint]

private lemma tube_resistance (r : ℝ) (hr : 0 < r) :
    (tube r hr).resistance = 1 / r ^ 4 := by
  simp only [tube, Tube.resistance, mul_one]
  field_simp [Real.pi_ne_zero, hr.ne']

/-! ## B. Ordered junctions, power, reversal and boundary cases -/

private lemma pair_drop (p₀ Q : ℝ) : seriesDrop pair p₀ Q = Q * (17 / 16) := by
  rw [seriesDrop_eq, Fin.sum_univ_two]
  norm_num [pair, tube_resistance]

-- At flow two the first tube drops two units and the second drops one eighth.
private lemma pair_junctions : junctionPressure pair 3 2 1 = 1 ∧
    junctionPressure pair 3 2 (Fin.last 2) = 7 / 8 := by
  constructor
  · have h := junctionPressure_step pair 3 2 (0 : Fin 2)
    norm_num [Fin.castSucc_zero, Tube.drop_eq, pair, tube_resistance] at h
    change 3 - junctionPressure pair 3 2 1 = 2 at h
    linarith
  · have h := pair_drop 3 2
    rw [seriesDrop] at h
    linarith

-- Doubling flow doubles the drop; the fourfold prediction of a square-law model is false.
private lemma linear_not_square : seriesDrop pair 3 2 = 2 * seriesDrop pair 3 1 ∧
    seriesDrop pair 3 2 ≠ 4 * seriesDrop pair 3 1 := by norm_num [pair_drop]

-- Reversing flow reverses the pressure drop, not the energy balance.
private lemma reverse_pair : seriesDrop pair 3 (-2) = -(17 / 8) ∧
    pumpPower pair 3 (-2) = 17 / 4 ∧ pumpPower pair 3 (-2) = pumpPower pair 3 2 := by
  norm_num [pumpPower, pair_drop]

private lemma empty_not_unique (p₀ : ℝ) :
    pumpPower Fin.elim0 p₀ 2 = 0 ∧ seriesDrop Fin.elim0 p₀ 2 = seriesDrop Fin.elim0 p₀ 0 := by
  simp [pumpPower_eq, seriesDrop_eq]

private lemma single_zero_iff (t : Tube) (p₀ Q : ℝ) :
    pumpPower (fun _ : Fin 1 => t) p₀ Q = 0 ↔ Q = 0 := by simp [pumpPower_eq_zero_iff]

-- Every prescribed signed drop has a realizing flow, and any other realizing flow is equal.
private lemma given_drop_existsUnique {n : ℕ} (t : Fin (n + 1) → Tube) (p₀ Δp : ℝ) :
    ∃! Q, seriesDrop t p₀ Q = Δp := by
  refine ⟨Δp / ∑ i, (t i).resistance, (seriesDrop_eq_iff ..).2 rfl, ?_⟩
  exact fun Q h => (seriesDrop_eq_iff t p₀ Q Δp).1 h

end PoiseuilleSeriesTest
