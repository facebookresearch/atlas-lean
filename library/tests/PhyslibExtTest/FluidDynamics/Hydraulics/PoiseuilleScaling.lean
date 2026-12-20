/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests of vessel resistance under Poiseuille's law

Concrete resistances and flows for unit-length vessels of several radii.

## i. Overview

A unit-length vessel carrying a fluid of viscosity `π / 8` has resistance `1 / r⁴`, so the
radius-one vessel has unit resistance. Its half-radius and double-radius versions satisfy the
hypotheses of the scaling clauses, which then give concrete resistances and flows.

## ii. Key results

The ratio of drop to flow at a negative flow, the resistances `16`, `1 / 16` and `1 / 81` at the
radii `1 / 2`, `2` and `3`, and, at the drop of the unit flow through the radius-one vessel, the
flow `16` and not `2` through the radius-two vessel.

## iii. Table of contents

- A. Unit-length vessels

## iv. References

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax (2022), Section 20.2.
-/

namespace PoiseuilleScalingTest

open FluidDynamics.Hydraulics.PoiseuilleSeries FluidDynamics.Hydraulics.PoiseuilleScaling

/-! ## A. Unit-length vessels -/

/-- A unit-length vessel of radius `r` carrying a fluid of viscosity `π / 8`. -/
private noncomputable def vessel (r : ℝ) (hr : 0 < r) : Tube :=
  ⟨Real.pi / 8, 1, r, div_pos Real.pi_pos (by norm_num), zero_lt_one, hr⟩

private lemma vessel_resistance (r : ℝ) (hr : 0 < r) :
    (vessel r hr).resistance = 1 / r ^ 4 := by
  simp only [vessel, Tube.resistance, mul_one]
  field_simp [Real.pi_ne_zero, hr.ne']

private lemma unit_vessel_resistance : (vessel 1 one_pos).resistance = 1 := by
  rw [vessel_resistance]
  norm_num

-- The ratio of pressure drop to flow is the unit resistance at a negative flow too.
example : (vessel 1 one_pos).drop (-3) / (-3) = 1 := by
  rw [(poiseuille_resistance_scaling (vessel 1 one_pos)).1.1 (-3) (by norm_num),
    unit_vessel_resistance]

-- Halving the radius gives resistance `16`, doubling it gives `1 / 16`, as `1 / r⁴` predicts.
example : (vessel (1 / 2) (by norm_num)).resistance = 16 ∧
    (vessel 2 two_pos).resistance = 1 / 16 := by
  have h := poiseuille_resistance_scaling (vessel 1 one_pos)
  refine ⟨?_, ?_⟩
  · rw [h.2.2.1 (vessel (1 / 2) (by norm_num)) rfl rfl (by norm_num [vessel]),
      unit_vessel_resistance]
    norm_num
  · rw [h.2.2.2 (vessel 2 two_pos) rfl rfl (by norm_num [vessel]), unit_vessel_resistance]

-- The general clause at `k = 3`: the resistance becomes `3⁻⁴ = 1 / 81`.
example : (vessel 3 (by norm_num)).resistance = 1 / 81 := by
  rw [((poiseuille_resistance_scaling (vessel 1 one_pos)).2.1 3 (by norm_num)
    (vessel 3 (by norm_num)) rfl rfl (by norm_num [vessel])).1, unit_vessel_resistance]
  norm_num

-- At a fixed pressure drop, doubling the radius multiplies the flow by `16`: the flow `16`
-- through the double-radius vessel gives the drop of the unit flow through the radius-one
-- vessel, and the flow `2` does not.
example : (vessel 2 two_pos).drop 16 = (vessel 1 one_pos).drop 1 ∧
    (vessel 2 two_pos).drop 2 ≠ (vessel 1 one_pos).drop 1 := by
  have h := ((poiseuille_resistance_scaling (vessel 1 one_pos)).2.1 2 two_pos (vessel 2 two_pos)
    rfl rfl (by norm_num [vessel])).2 1
  exact ⟨(h 16).2 (by norm_num), fun h2 => absurd ((h 2).1 h2) (by norm_num)⟩

end PoiseuilleScalingTest
