/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.DiscLaplacian
import MathlibExt.Analysis.Complex.DiscHelgasonTransform
import Mathlib.Tactic.NormNum

/-! Conventions at the disc centre and at the constant spectral parameter. -/

open Complex Complex.UnitDisc

example (z : UnitDisc) : poincareDistance 0 z = 2 * Real.artanh ‖(z : ℂ)‖ := by
  simp [poincareDistance]

example (b : Circle) (z : UnitDisc) : horocyclicWave (I / 2) b z = 1 := by
  have h : I * (I / 2) + 1 / 2 = 0 := by rw [← mul_div_assoc, I_mul_I]; ring
  rw [horocyclicWave, h, zero_mul, exp_zero]

example (b : Circle) (z : UnitDisc) :
    discLaplacian (horocyclicWave 0 b) z = -(1 / 4) * horocyclicWave 0 b z := by
  simpa using discLaplacian_horocyclicWave 0 b z

example : ((specialUnitaryMap (5 / 3) (4 / 3) (by norm_num [normSq_apply, div_re, div_im]) 0 :
    UnitDisc) : ℂ) = 4 / 5 := by
  norm_num [specialUnitaryMap, map_ofNat]

example (k : ℝ → ℂ) (ρ : ℂ) (b₁ b₂ : Circle) :
    helgasonTransform (fun z ↦ k (poincareDistance 0 z)) ρ b₁ =
      helgasonTransform (fun z ↦ k (poincareDistance 0 z)) ρ b₂ := by
  rw [helgasonTransform_originProfile, helgasonTransform_originProfile]
