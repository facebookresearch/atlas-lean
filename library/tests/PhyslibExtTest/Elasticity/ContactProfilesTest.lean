/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.ContactProfiles
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Tests for Huber profiles

An interior point with a negative quadratic parameter gives distinct normal and shear values.

## i. Overview

Use curvature radius 120, contact radius 6 and modulus `30π` at radius 5 and depth 2.

## ii. Key results

The pressure scale is two. The two signed components therefore differ from their normalized
values, and the off-diagonal entry selects the depth column rather than the depth row.

## iii. Table of contents

* A. Exact values and the depth normal

## iv. References

* `PhyslibExt.Elasticity.ContactProfiles`

## A. Exact values and the depth normal
-/

open Real ContactProfiles

/-- A paraboloid with pressure scale two. -/
private noncomputable def tip : Tip :=
  ⟨120, 6, 30 * π, by norm_num, by norm_num, mul_pos (by norm_num) pi_pos⟩

/-- Here `r² + z² - a² = -7`, yet the auxiliary root is positive. -/
example : profile tip 5 = 5 / 48 ∧ aux tip 5 2 = 9 ∧
    normal tip 5 2 = -16 / 25 ∧ shear tip 5 2 = -8 / 25 := by
  norm_num [profile, normal, shear, aux, tip]

/-- A nonsymmetric test matrix distinguishes the radial shear entry from its transpose.
It tests only the traction convention. -/
example :
    let σ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, -16 / 25; 0, 0, 0; 0, 0, -32 / 25]
    Elasticity.traction σ (Pi.single 2 1) 2 / scale tip = normal tip 5 2 ∧
    Elasticity.traction σ (Pi.single 2 1) 0 / scale tip = shear tip 5 2 := by
  intro σ
  have hs : scale tip = 2 := by
    rw [scale, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) pi_pos.ne') tip.curvature.ne')]
    dsimp [tip]
    ring
  obtain ⟨_, _, _, _, _, _, _, _, _, traction⟩ := rules tip 5 2 (by norm_num) (by norm_num)
  apply (traction σ).mpr
  rw [hs]
  norm_num [σ, normal, shear, aux, tip]
