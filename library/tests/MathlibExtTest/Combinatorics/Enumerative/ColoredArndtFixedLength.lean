/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ColoredArndtFixedLength
import Mathlib.Tactic.NormNum

/-! # Regression tests for colored Arndt compositions of fixed length -/

namespace MetaMathlibExt

open PowerSeries

private noncomputable abbrev series (k : ℕ) : PowerSeries ℤ :=
  mk fun n ↦ (coloredArndtCount n k : ℤ)

-- The empty composition is the only length-zero term.
example : series 0 = 1 := by
  simpa using coloredArndt_parts_mul 0

example : series 1 * (1 - X) ^ 2 = X := by
  simpa using coloredArndt_parts_mul 1

example : series 2 * ((1 - X) ^ 4 * (1 + X) ^ 3) = X ^ 3 * (X ^ 2 + X + 2) := by
  simpa using coloredArndt_parts_mul 2

example : series 3 * ((1 - X) ^ 6 * (1 + X) ^ 3) = X ^ 4 * (X ^ 2 + X + 2) := by
  simpa using coloredArndt_parts_mul 3

-- Check some weights directly from the counting definition, independently of the formula.
example : coloredArndtCount 0 0 = 1 := by decide
example : coloredArndtCount 0 1 = 0 ∧ coloredArndtCount 1 1 = 1 := by decide
example : coloredArndtCount 2 2 = 0 ∧ coloredArndtCount 3 2 = 2 := by decide
example : coloredArndtCount 3 3 = 0 ∧ coloredArndtCount 4 3 = 2 := by decide

private noncomputable abbrev cleared (k : ℕ) : PowerSeries ℤ :=
  series k * ((1 - X) ^ (2 * k) * (1 + X) ^ (3 * (k / 2)))

-- Five minimal pairs have weight fifteen and two color choices each. The
-- extra singleton in the odd case increases the minimal weight by one.
example : coeff 14 (cleared 10) = 0 := by
  unfold cleared series
  rw [coloredArndt_parts_mul]
  norm_num [coeff_X_pow_mul']

example : coeff 15 (cleared 10) = 32 := by
  unfold cleared series
  rw [coloredArndt_parts_mul]
  norm_num [coeff_X_pow_mul', coeff_zero_eq_constantCoeff, map_ofNat]

example : coeff 15 (cleared 11) = 0 := by
  unfold cleared series
  rw [coloredArndt_parts_mul]
  norm_num [coeff_X_pow_mul']

example : coeff 16 (cleared 11) = 32 := by
  unfold cleared series
  rw [coloredArndt_parts_mul]
  norm_num [coeff_X_pow_mul', coeff_zero_eq_constantCoeff, map_ofNat]

end MetaMathlibExt
