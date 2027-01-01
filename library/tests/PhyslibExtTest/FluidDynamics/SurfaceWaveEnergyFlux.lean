/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.SurfaceWaveEnergyFlux
import Mathlib.Tactic.NormNum

/-!
# Tests for surface-wave flux

These examples evaluate work integrals for two nonzero modes.

## i. Overview

Choose unit depth for the gravity wave and unequal densities for the capillary wave.

## ii. Key results

For the first wave the mean energy is one, so pressure work gives the group velocity
itself. For the second, the two contributions to the power are one and two.

## iii. Table of contents

* A. Gravity wave
* B. Capillary wave

## iv. References

* `PhyslibExt.FluidDynamics.SurfaceWaveEnergyFlux`

## A. Gravity wave
-/

open Real FluidDynamics MathlibExt.Analysis.ODE.ControlAffineAveraging

example :
    let w := √(tanh 1)
    let φ := fun X y t => 1 / w / cosh 1 * cosh (y + 1) * cos (X - w * t)
    periodMean (2 * π / w) (fun t =>
      ∫ y in (-1 : ℝ)..0, 2 * deriv (φ 2 y) t * (-deriv (fun X => φ X y t) 2)) =
        w / 2 * (1 + 2 / sinh 2) := by
  obtain ⟨e, _, f, _⟩ := gravityWave_energyFlux 2 1 1 1 1 2 (by norm_num) one_pos one_pos
    one_pos one_pos
  rw [e] at f
  simpa only [one_mul, one_pow, mul_one, div_one, div_self (by norm_num : (2 : ℝ) ≠ 0)] using f

/-! ## B. Capillary wave -/

example :
    let φ₁ := fun X y t => -exp y * sin (X - t)
    let φ₂ := fun X y t => exp (-y) * sin (X - t)
    let η := fun X t => cos (X - t)
    let Fp := periodMean (2 * π) fun t =>
      (∫ y in Set.Iio (0 : ℝ), deriv (φ₁ 1 y) t * (-deriv (fun X => φ₁ X y t) 1)) +
      ∫ y in Set.Ioi (0 : ℝ), 3 * deriv (φ₂ 1 y) t * (-deriv (fun X => φ₂ X y t) 1)
    let Fγ := periodMean (2 * π) fun t => -4 * deriv (fun X => η X t) 1 * deriv (η 1) t
    Fp = 1 ∧ Fγ = 2 ∧ Fp + Fγ = 3 := by
  obtain ⟨e, p, _, s, _, f, _⟩ := capillaryWave_energyFlux 1 3 4 1 1 1 one_pos
    (by norm_num) (by norm_num) one_pos one_pos
  rw [e] at p s f
  norm_num at p s f ⊢
  exact ⟨p, s, f⟩
