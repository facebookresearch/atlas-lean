/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.TravellingGravityWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tests for travelling gravity waves

Exercise the two directions of the characterisation at unit depth, gravity and wavenumber.

## i. Overview

The first test obtains a solution with negative elevation amplitude and checks the time
derivative of its potential at the surface. The second rules out a stationary mode without
assuming a sign for its potential amplitude.

## ii. Key results

Examples only.

## iii. Table of contents

* A. A nonzero travelling wave
* B. The zero-frequency endpoint

## iv. References

* `PhyslibExt.EarthScience.TravellingGravityWave`
-/

open EarthScience Real Set

/-! ## A. A nonzero travelling wave -/

example (t : ℝ) :
    let ω := √(tanh 1)
    HasDerivAt (fun u => -1 / ω * sin (-(ω * u))) (cos (ω * t)) t := by
  intro ω
  have h := travelling_gravity_wave (a := -1) (b := -1 / ω) one_pos one_pos one_pos
    (by norm_num) (show 0 ≤ ω from sqrt_nonneg _)
  obtain ⟨-, -, -, -, -, hs⟩ := h.mpr (by simp [ω])
  simpa [(cosh_pos _).ne'] using (hs 0 t).2

/-! ## B. The zero-frequency endpoint -/

example (b : ℝ) :
    let η (x _t : ℝ) := cos x
    let φ (x z _t : ℝ) := b * (cosh (z + 1) / cosh 1) * sin x
    ¬ (ContDiff ℝ 1 (fun u : ℝ × ℝ => η u.1 u.2) ∧
      ContDiffOn ℝ 1 (fun u : ℝ × ℝ × ℝ => φ u.1 u.2.1 u.2.2) (univ ×ˢ Icc (-1) 0 ×ˢ univ) ∧
      (∀ t, ContDiffOn ℝ 2 (fun u : ℝ × ℝ => φ u.1 u.2 t) (univ ×ˢ Ioo (-1) 0)) ∧
      (∀ x z t : ℝ, z ∈ Ioo (-1) 0 →
        deriv (deriv (fun u => φ u z t)) x + deriv (deriv (fun u => φ x u t)) z = 0) ∧
      (∀ x t, HasDerivAt (fun z => φ x z t) 0 (-1)) ∧
      (∀ x t, HasDerivAt (η x) (deriv (fun z => φ x z t) 0) t ∧
        HasDerivAt (φ x 0) (-η x t) t)) := by
  intro η φ h
  have ht : 0 < tanh 1 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr one_pos) (cosh_pos _)
  have hi := travelling_gravity_wave (b := b) one_pos one_pos one_pos one_ne_zero
    (le_refl (0 : ℝ))
  have he := (hi.mp (by simpa [η, φ] using h)).1
  exact (sqrt_pos.mpr ht).ne (by simpa using he)
