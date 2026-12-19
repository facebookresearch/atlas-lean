/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Engineering.MoistureAndResidue
import Mathlib.Tactic.NormNum

/-!
# Moisture-and-residue checks

Concrete consumers of `WantedExt.Chemistry.moisture_and_residue`: definition
and wet-basis form, bounds, complementarity and percentages, tare invariance,
the additive mass-balance error formula on a non-degenerate instance with
retained water and escaped solids, and the ideal-drying identification.

## i. Overview

These are elaboration and value checks, not new results. The basic instance
uses `m = 10`, `r = 4`; the error instance uses `m = 10`, `r = 9 / 2` with
`retained = 1` and `escaped = 1 / 2`; the ideal instance uses `mw = 6`,
`ms = 4` with all error terms zero.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Basic fractions and tare invariance
- B. Mass-balance error formula and ideal drying

## iv. References

- `WantedExt.Chemistry.moisture_and_residue`
- D. J. McClements, Determination of Moisture and Total Solids, §§3.4.1 and 3.4.3,
  https://people.umass.edu/~mcclemen/581Moisture.html (drying measurements and qualitative error
  mechanisms only). The additive balance is a modeling assumption of this statement, not a formula
  from McClements.
-/

namespace PhyslibExtTest.Engineering.MoistureAndResidue

open WantedExt.Chemistry

/-! ## A. Basic fractions and tare invariance -/

/-- Apparent moisture of the `m = 10`, `r = 4` portion is `3 / 5`. -/
example : apparentMoisture 10 4 = 3 / 5 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hdef, -, -, -, -, -, -, -, -⟩ := h
  calc apparentMoisture 10 4 = (10 - 4) / 10 := hdef
    _ = 3 / 5 := by norm_num

/-- The apparent fraction equals the wet-basis form on `(m - r, r)`. -/
example : apparentMoisture 10 4 = Engineering.Process.Drying.wetBasis (10 - 4) 4 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, hwet, -, -, -, -, -, -, -⟩ := h
  exact hwet

/-- The apparent fraction lies in `[0, 1]` on the basic instance. -/
example : 0 ≤ apparentMoisture 10 4 ∧ apparentMoisture 10 4 ≤ 1 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, hnonneg, hle, -, -, -, -, -⟩ := h
  exact ⟨hnonneg, hle⟩

/-- Residue fraction and apparent moisture sum to one. -/
example : (4 : ℝ) / 10 = 1 - apparentMoisture 10 4 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, hcompl, -, -, -, -⟩ := h
  exact hcompl

example : apparentMoisture 10 4 + (4 : ℝ) / 10 = 1 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, hsum, -, -, -⟩ := h
  exact hsum

/-- Percentages are complementary. -/
example : 100 * ((4 : ℝ) / 10) = 100 - 100 * apparentMoisture 10 4 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, hperc, -, -⟩ := h
  exact hperc

/-- A common tare shift of `3` leaves the apparent fraction unchanged. -/
example : apparentMoisture ((10 + 3) - 3) ((4 + 3) - 3) = apparentMoisture 10 4 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, htare, -⟩ := h
  exact htare 3

/-! ## B. Mass-balance error formula and ideal drying -/

/-- Error formula with retained water `1` and escaped solids `1 / 2`. -/
example : apparentMoisture 10 (9 / 2) = (6 - 1 - 0 + 1 / 2 - 0 + 0 - 0 - 0 - 0) / 10 := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 (9 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, herr⟩ := h
  have herrInst := herr 6 4 1 0 (1 / 2) 0 0 0 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨herrEq, -⟩ := herrInst
  exact herrEq

/-- Ideal drying identifies mass loss, residue, wet basis and residue ratio. -/
example : (10 : ℝ) - 4 = 6 ∧ (4 : ℝ) = 4 ∧
    apparentMoisture 10 4 = Engineering.Process.Drying.wetBasis 6 4 ∧
    (4 : ℝ) / 10 = 4 / (6 + 4) := by
  have h := WantedExt.Chemistry.moisture_and_residue 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, herr⟩ := h
  have herrInst := herr 6 4 0 0 0 0 0 0 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, hideal⟩ := herrInst
  exact hideal rfl rfl rfl rfl rfl rfl rfl rfl

end PhyslibExtTest.Engineering.MoistureAndResidue
