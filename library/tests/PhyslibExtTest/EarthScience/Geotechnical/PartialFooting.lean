/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.Geotechnical.PartialFooting
import Mathlib.Tactic.NormNum

/-!
# Checks for a wall footing in partial contact

A width of six supports a force of eighteen at distance two from the toe.

## i. Overview

Take a base of width twelve and eccentricity of magnitude four. The toe pressure is six.
Halving the contact width and doubling the pressure preserves the force but not the moment.

## ii. Key results

Examples check both signs of the eccentricity, pressure on and off the contact interval,
and exclusion of the endpoints of the partial-contact regime.

## iii. Table of contents

- A. The pressure diagram and balances
- B. The limits of partial contact

## iv. References

- `PhyslibExt.EarthScience.Geotechnical.PartialFooting`
-/

open EarthScience.PartialFooting

/-! ## A. The pressure diagram and balances -/

/-- The peak is at the toe, with half the pressure midway to the cutoff and none beyond. -/
example : pressure 6 6 0 = 6 ∧ pressure 6 6 3 = 3 ∧ pressure 6 6 6 = 0 ∧ pressure 6 6 9 = 0 := by
  norm_num [pressure]

/-- Reversing the sign of eccentricity leaves the same distance to the toe. -/
example : equilibrium 12 18 4 6 6 ∧ equilibrium 12 18 (-4) 6 6 := by
  obtain ⟨ha, hm⟩ := pressure_integrals (by norm_num : (0 : ℝ) < 6) 6
  norm_num [equilibrium, ha, hm]

/-- A narrower diagram with the same force has its centroid too close to the toe. -/
example : (∫ x in (0 : ℝ)..3, pressure 3 12 x) = 18 ∧ ¬equilibrium 12 18 4 3 12 := by
  obtain ⟨ha, hm⟩ := pressure_integrals (by norm_num : (0 : ℝ) < 3) 12
  norm_num [equilibrium, ha, hm]

/-! ## B. The limits of partial contact -/

/-- Neither the edge of the middle third nor a resultant at the toe is in the regime. -/
example (b P : ℝ) : ¬equilibrium 12 18 2 b P ∧ ¬equilibrium 12 18 (-6) b P := by
  norm_num [equilibrium]
