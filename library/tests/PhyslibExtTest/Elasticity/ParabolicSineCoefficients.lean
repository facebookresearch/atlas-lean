/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.ParabolicSineCoefficients
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks for the parabolic beam profile

The first mode tests the unnormalized integral, the second tests cancellation, and
the third tests the cubic decay. A half-integer mode retains the sine endpoint term.
-/

open BeamModes Real

example : (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * sin (π * x)) = -2 / (5 * π ^ 3) := by
  have h := sineCoeff_parabolicDeflection ⟨1, by decide⟩
  norm_num at h
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [h]
  ring

example : 2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * sin (2 * π * x)) = 0 := by
  have h := sineCoeff_parabolicDeflection ⟨2, by decide⟩
  norm_num at h
  rw [h, mul_zero]

example : 2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * sin (3 * π * x)) =
    -4 / (135 * π ^ 3) := by
  have h := sineCoeff_parabolicDeflection ⟨3, by decide⟩
  norm_num [Nat.even_iff] at h
  rw [h]
  ring

example : 2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * sin (π / 2 * x)) =
    (π / 2 - 2) / (5 * (π / 2) ^ 3) := by
  rw [integral_parabolicDeflection_mul_sin (div_ne_zero pi_ne_zero two_ne_zero),
    sin_pi_div_two, cos_pi_div_two]
  ring
