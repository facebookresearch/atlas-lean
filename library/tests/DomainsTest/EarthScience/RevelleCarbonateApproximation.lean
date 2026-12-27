/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.RevelleCarbonateApproximation
import Mathlib.Tactic.NormNum

/-!
# Checks for the reduced Revelle factor

The factor at a carbon-to-alkalinity ratio of 3/4 is 9. At 4/5 we test the actual
logarithmic derivative for arbitrary positive dissociation constants.
-/

open EarthScience

example :
    (revelleCarbonateApproximation 1000 1 4 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).val = 9 := by
  norm_num [revelleCarbonateApproximation]

example (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (h₂ : 0 < K₂) :
    HasDerivAt (fun t => Real.log (K₂ / K₁ * (2 * Real.exp t - 5) ^ 2 / (5 - Real.exp t)))
      (28 / 3) (Real.log 4) := by
  let R := revelleCarbonateApproximation K₁ K₂ 5 4 h₁ h₂ (by norm_num) (by norm_num)
  have hR : R.val = 28 / 3 := by norm_num [R, revelleCarbonateApproximation]
  rw [← hR]
  exact R.property.2
