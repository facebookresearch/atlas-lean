/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum

import PhyslibExt.Circuits.PassiveLoadReflection
import PhyslibExt.ClassicalMechanics.Acoustics.InterfaceReflectance

/-!
# Intensity reflectance checks

Focused checks for `PhyslibExt.ClassicalMechanics.Acoustics.InterfaceReflectance`: the fat and
muscle impedances `1.34 × 10⁶` and `1.70 × 10⁶` give a reflectance between `0.0140` and `0.0141`;
densities `1000` and `1500` with speeds `1500` and `1000` give matched impedances and no
reflection; the impedances `1` and `3` give a nonzero reflectance, `1 / 4`; and for real impedances
the reflectance is the square of the resistive-load reflection coefficient of
`PhyslibExt.Circuits.PassiveLoadReflection`.

These are elaboration and non-vacuity checks, not new results.
-/

open Acoustics

/-- Fat and muscle: `0.0140 < intensityReflectance (1.34 × 10⁶) (1.70 × 10⁶) < 0.0141`, and the
reflectance lies in `[0, 1)`. -/
example : 0.0140 < intensityReflectance 1340000 1700000 ∧
    intensityReflectance 1340000 1700000 < 0.0141 ∧
    intensityReflectance 1340000 1700000 ∈ Set.Ico 0 1 := by
  refine ⟨by norm_num [intensityReflectance], by norm_num [intensityReflectance],
    intensityReflectance_mem_Ico (by norm_num) (by norm_num)⟩

/-- Densities `1000` and `1500` with speeds `1500` and `1000` give the same impedance, so the
reflectance is `0`. -/
example : intensityReflectance (1000 * 1500) (1500 * 1000) = 0 := by
  rw [show (1500 : ℝ) * 1000 = 1000 * 1500 by norm_num]
  exact intensityReflectance_self _

/-- The impedances `1` and `3` do not match, and the reflectance is `1 / 4`. -/
example : intensityReflectance 1 3 ≠ 0 ∧ intensityReflectance 1 3 = 1 / 4 := by
  refine ⟨fun h => ?_, by norm_num [intensityReflectance]⟩
  have := (intensityReflectance_eq_zero_iff (by norm_num : (0 : ℝ) < 1 + 3)).1 h
  norm_num at this

/-- For real impedances, `intensityReflectance Z₁ Z₂` is the square of
`resistiveReflection Z₂ Z₁`. -/
example (Z₁ Z₂ : ℝ) :
    intensityReflectance Z₁ Z₂ =
      PhyslibExt.Circuits.PassiveLoadReflection.resistiveReflection Z₂ Z₁ ^ 2 := by
  simp [intensityReflectance, PhyslibExt.Circuits.PassiveLoadReflection.resistiveReflection]
