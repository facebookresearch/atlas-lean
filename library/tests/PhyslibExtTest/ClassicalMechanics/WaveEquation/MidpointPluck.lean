/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.WaveEquation.MidpointPluck
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint pluck checks

The first three nonzero modes check normalization, sign and decay. At mode two
the rising integral equals the reversed falling integral. A frequency between modes
also tests the right endpoint term.
-/

open Real PhyslibExt.ClassicalMechanics.WaveEquation

example : midpointPluckCoeff 1 = 4 / (5 * π ^ 2) := by
  simpa using (midpointPluck_sineCoefficients.1 1 (by decide)).2

example : midpointPluckCoeff 3 = -4 / (45 * π ^ 2) := by
  have h := (midpointPluck_sineCoefficients.2 2 (by decide)).2
  norm_num at h
  exact h

example : midpointPluckCoeff 5 = 4 / (125 * π ^ 2) := by
  have h := (midpointPluck_sineCoefficients.2 3 (by decide)).2
  norm_num at h
  exact h

example : (∫ x in (0 : ℝ)..1, x / 10 * sin (π * x)) =
    ∫ x in (2 : ℝ)..1, (2 - x) / 10 * sin (π * x) := by
  have h := (midpointPluck_sineCoefficients.1 2 (by decide)).1
  rw [Nat.cast_ofNat, show 2 * π / 2 = π by ring] at h
  rw [intervalIntegral.integral_symm 1 2]
  exact eq_neg_of_add_eq_zero_left
    (h.symm.trans (midpointPluck_sineCoefficients.2 1 (by decide)).1)

example : (∫ x in (0 : ℝ)..1, x / 10 * sin (π / 4 * x)) +
    (∫ x in (1 : ℝ)..2, (2 - x) / 10 * sin (π / 4 * x)) =
    (√2 - 1) / (10 * (π / 4) ^ 2) := by
  rw [integral_midpointPluck_mul_sin (show π / 4 ≠ 0 by positivity),
    sin_pi_div_four, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
  ring
