/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Radial conduction resistance of a cylindrical sleeve

## i. Overview

The steady radial conduction resistance of a cylindrical sleeve with inner radius `a`, outer
radius `b`, length `L` and uniform isotropic thermal conductivity `k` is
`log (b / a) / (2 * π * k * L)`. For `0 < a ≤ b`, `0 < L` and `0 < k` it is positive when the
sleeve has positive thickness and zero when the sleeve is absent.

## ii. Key results

- `WantedExt.Physics.radialConductionResistance`: the resistance.
- `WantedExt.Physics.radialConductionResistance_spec`: its formula, its positivity for positive
  thickness, and its vanishing for an absent sleeve.

## iii. Table of contents

- A. The resistance and its basic properties

## iv. References

- J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook*, sixth edition, version 6.00,
  §2.3, Example 2.4, equation (2.22), p. 66, and Example 2.6.
-/

@[expose] public section

namespace WantedExt.Physics

/-!
## A. The resistance and its basic properties
-/

/-- Radial conduction resistance in kelvins per watt, with radii `a`, `b` and length `L` in
metres and uniform isotropic thermal conductivity `k` in watts per metre-kelvin. The radial
conduction resistance is `log(b/a) / (2πkL)`. The physical meaning requires `0 < a`, `a ≤ b`,
`0 < L` and `0 < k`. -/
noncomputable def radialConductionResistance (a b L k : ℝ) : ℝ :=
  Real.log (b / a) / (2 * Real.pi * k * L)

/-- For a cylindrical sleeve with inner radius `a > 0`, outer radius `b ≥ a`, length `L > 0`
and uniform isotropic thermal conductivity `k > 0`, the radial conduction resistance is
`log (b / a) / (2 * π * k * L)`. It is positive for positive thickness (`a < b`) and zero when
the sleeve is absent (`b = a`).

The parameters are real-valued SI measurements: `a`, `b` and `L` are in metres, and `k` is in
watts per metre-kelvin, so the resistance is in kelvins per watt. The constant scalar `k`
represents uniform isotropic conductivity. This is conduction resistance alone; heat transfer
to the surrounding fluid is not included.

Source: J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook*, sixth edition,
version 6.00, §2.3, Example 2.4, equation (2.22), p. 66, and the no-insulation comparison in
Example 2.6, https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf. -/
theorem radialConductionResistance_spec {a b L k : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) (hk : 0 < k) :
    radialConductionResistance a b L k = Real.log (b / a) / (2 * Real.pi * k * L) ∧
    (a < b → 0 < radialConductionResistance a b L k) ∧
    radialConductionResistance a a L k = 0 := by
  refine ⟨rfl, fun hlt => ?_, ?_⟩
  · exact div_pos (Real.log_pos ((one_lt_div ha).mpr hlt)) (by positivity)
  · simp [radialConductionResistance, div_self ha.ne']

end WantedExt.Physics
