/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.IsothermalVerticalColumn
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An isothermal disk with scale height three

Check the density two scale heights below the midplane and the mass of the full column.

## i. Overview

Take `G = 4`, `M = 300³`, `R = 300` and sound speed `6`. The Keplerian frequency is `2`
and the scale height is `3`, one hundredth of the radius. For the density
`ρ(z) = 5 exp(-z²/18)`, the pressure is `36 ρ` and its derivative is `-4 z ρ`.

## ii. Key results

The example verifies hydrostatic balance at every height. It then uses the column law
to get `ρ(-6) = 5 exp(-2)`, integrability and column density `15 √(2π)`.

## iii. Table of contents

- A. A Gaussian profile below the midplane and across the whole column

## iv. References

- `PhyslibExt.EarthScience.IsothermalVerticalColumn`
-/

open EarthScience MeasureTheory Real

/-! ## A. A Gaussian profile below the midplane and across the whole column -/

example :
    let ρ : ℝ → ℝ := fun z => 5 * exp (-(z ^ 2) / 18)
    ρ (-6) = 5 * exp (-2) ∧ Integrable ρ ∧ (∫ z : ℝ, ρ z) = 15 * √(2 * π) := by
  intro ρ
  have hΩ : √((4 : ℝ) * 300 ^ 3 / 300 ^ 3) = 2 := by
    rw [show (4 : ℝ) * 300 ^ 3 / 300 ^ 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ (z : ℝ) : 0 < ρ z := mul_pos (by norm_num : (0 : ℝ) < 5) (exp_pos _)
  have hd (z : ℝ) : HasDerivAt ρ (-ρ z * z / 9) z := by
    refine ((((hasDerivAt_pow 2 z).neg.div_const 18).exp).const_mul 5).congr_deriv ?_
    norm_num [ρ]
    ring
  have hbal (z : ℝ) :
      deriv (fun t => 6 ^ 2 * ρ t) z = -ρ z * (√((4 : ℝ) * 300 ^ 3 / 300 ^ 3)) ^ 2 * z := by
    rw [hΩ, ((hd z).const_mul ((6 : ℝ) ^ 2)).deriv]
    ring
  obtain ⟨hprofile, hint, hcolumn⟩ := isothermalDisk_verticalColumn
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 300 ^ 3)
    (by norm_num : (0 : ℝ) < 300) (by norm_num : (0 : ℝ) < 6)
    hρ (fun z => (hd z).differentiableAt) hbal
  refine ⟨?_, hint, ?_⟩
  · rw [hprofile (-6), hΩ]
    norm_num [ρ]
  · rw [hcolumn, hΩ]
    norm_num [ρ]
    ring
