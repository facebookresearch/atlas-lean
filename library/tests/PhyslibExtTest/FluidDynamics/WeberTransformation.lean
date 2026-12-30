/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.WeberTransformation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Checks for Weber's transformation

The motion $X(a,t)=(1+t)a$ has constant velocity along each particle but not across labels.

## i. Overview

Use zero pressure and body-force potential, unit density, and the identity pressure primitive.
This example tests the momentum equation alone, without a mass balance.

## ii. Key results

The oriented potential at time $-1/2$ is $\lVert a\rVert^2/4$. Weber's equation gives its
label derivative at arbitrary times, even with a singleton pressure interval.

## iii. Table of contents

- A. Velocity and deformation
- B. The potential and its derivative

## iv. References

- `PhyslibExt.FluidDynamics.WeberTransformation`
-/

open Set FluidDynamics.MaterialMotion
open scoped InnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "State" => (Space × ℝ)

/-! ## A. Velocity and deformation -/

private noncomputable def expansion (x : State) : Space := (1 + x.2) • x.1

private lemma expansion_deriv (x y : State) :
    fderiv ℝ expansion x y = (1 + x.2) • y.1 + y.2 • x.1 := by
  have hd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_add 1).smul hasFDerivAt_fst
  rw [show fderiv ℝ expansion x = _ from hd.fderiv]
  rfl

private lemma velocity : dt expansion = Prod.fst := by
  funext x
  simp [dt, expansion_deriv]

/-! ## B. The potential and its derivative -/

example (a : Space) : chi expansion (fun _ => 0) (fun _ => 0) id (-1 / 2) a = ‖a‖ ^ 2 / 4 := by
  simp only [chi, integrand, velocity, id_eq, add_zero, zero_sub, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

example (a w : Space) (t : ℝ) :
    fderiv ℝ (chi expansion (fun _ => 0) (fun _ => 0) id t) a w = -t * ⟪w, a⟫_ℝ := by
  have cx : ContDiff ℝ 2 expansion := (contDiff_const.add contDiff_snd).smul contDiff_fst
  have result := weber isOpen_univ isPreconnected_univ isOpen_univ ordConnected_univ (mem_univ 0)
    expansion (fun _ => 0) (fun _ => 0) (fun _ => 1) id cx.contDiffOn contDiffOn_const
    contDiffOn_const (by simp [expansion]) {0} ordConnected_singleton (fun _ _ => rfl)
    continuousOn_const (fun _ _ => zero_lt_one)
    (fun q _ => by simpa using (hasDerivAt_id q).hasDerivWithinAt (s := ({0} : Set ℝ)))
    (by intro x _ u; rw [velocity]; simp [dt, da, fderiv_fst]) a (mem_univ _) t (mem_univ _)
  have h := result.2 w
  simp only [velocity, da, expansion_deriv, zero_smul, add_zero, real_inner_smul_left] at h
  calc
    _ = ⟪w, a⟫_ℝ - (1 + t) * ⟪w, a⟫_ℝ := by rw [h, sub_sub_cancel]
    _ = _ := by ring
