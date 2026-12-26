/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.GoldreichPealeSpinOrbitCapture
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary cases for spin–orbit capture

Check the circular coefficients and the two regimes of the capture law.

## i. Overview

At zero eccentricity the synchronous resonance survives, whereas the 3:2 coefficient vanishes.

## ii. Key results

The weak-torque limit is capped at one. The undamped result allows zero frequency.

## iii. Table of contents

- A. Circular orbits
- B. Capture limits

## iv. References

- The model and limit in `PhyslibExt.EarthScience.GoldreichPealeSpinOrbitCapture`.
-/

open Real Set Filter MeasureTheory EarthScience.SpinOrbit
open scoped Topology

/-! ## A. Circular orbits -/

example : spinOrbitH 1 0 = 1 := by
  have h : kernel 1 0 = fun _ => 1 := by
    funext E
    unfold kernel
    norm_num [cos_two_mul', sin_two_mul]
    linear_combination (cos E ^ 2 + sin E ^ 2 + 1) * cos_sq_add_sin_sq E
  rw [spinOrbitH, h, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

-- At the 3:2 resonance the circular coefficient fails the strict positivity hypothesis.
example : spinOrbitH (3 / 2) 0 = 0 := by
  have h : kernel (3 / 2) 0 = cos := by
    funext E
    unfold kernel
    rw [show 2 * (3 / 2) * (E - 0 * sin E) = 2 * E + E by ring]
    rw [cos_add, sin_add, cos_two_mul', sin_two_mul]
    norm_num
    linear_combination cos E * (cos E ^ 2 + sin E ^ 2 + 1) * cos_sq_add_sin_sq E
  rw [spinOrbitH, h]
  simp

/-! ## B. Capture limits -/

-- The uncapped expression would give 4/3 here.
example (ω : ℝ) (hω : 0 < ω) :
    Tendsto (fun ε => captureFraction ω (ε * ω ^ 2) (ε * ω / π⁻¹))
      (𝓝[>] 0) (𝓝 1) := by
  have h := capture_limit hω (show 0 < π⁻¹ by positivity)
  rw [mul_inv_cancel₀ Real.pi_ne_zero, ite_eq_left (show (1 : ℝ) ≤ 2 by norm_num)] at h
  exact h

-- Above the transition, q = 4/π gives the nontrivial fraction 2/3.
example (ω : ℝ) (hω : 0 < ω) :
    Tendsto (fun ε => captureFraction ω (ε * ω ^ 2) (ε * ω / (4 / π)))
      (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have h := capture_limit hω (show 0 < 4 / π by positivity)
  rw [show π * (4 / π) = 4 by field_simp] at h
  norm_num at h
  exact h

-- At zero drag, only the torque must be positive. The frequency may vanish.
example : volume {δ | δ ∈ Ioc 0 (π * 1) ∧ IsCapturedAt 0 1 0 δ} = 0 :=
  capture_volume_zero 0 (by norm_num)
