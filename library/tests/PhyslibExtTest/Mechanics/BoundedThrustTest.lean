/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.BoundedThrust
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Checks for bounded-thrust dynamics

## i. Overview

Use the first coordinate direction for the prescribed burn and a radial gravity field.

## ii. Key results

The examples check the thrust ceiling, coasting, and exact cancellation of gravity.

## iii. Table of contents

* A. The burn at the thrust ceiling
* B. Gravity at a nonzero position

## iv. References

* `PhyslibExt.Mechanics.BoundedThrust`
-/

namespace PhyslibExtTest.Mechanics.BoundedThrust

open PhyslibExt.Mechanics.BoundedThrust PhyslibExt.Mechanics.SpaceTrajectoryModels

local notation "e₁" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-! ## A. The burn at the thrust ceiling -/

example : DynamicsAt 0 1 1 (fun s => burnPosition s • e₁) (fun s => burnVelocity s • e₁)
    burnMass 1 1 e₁ := by
  apply (dynamicsAt_burn_iff (Set.right_mem_Icc.mpr zero_le_one)).2
  simp [EuclideanSpace.single]

example : ¬ DynamicsAt 0 1 (1 / 2) (fun s => burnPosition s • e₁)
    (fun s => burnVelocity s • e₁) burnMass 0 1 e₁ := by
  rw [dynamicsAt_burn_iff (Set.left_mem_Icc.mpr zero_le_one)]
  norm_num

/-! ## B. Gravity at a nonzero position -/

example : DynamicsAt (fun x => -x) 2 2 (fun _ => e₁) (fun s => s • (-e₁))
    (fun _ => 3) 0 0 e₁ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [Set.mem_Icc],
    by simp [EuclideanSpace.single], ?_, ?_, ?_⟩
  · simpa using hasDerivAt_const (0 : ℝ) e₁
  · simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (-e₁)
  · simpa using hasDerivAt_const (0 : ℝ) (3 : ℝ)

example : ¬ DynamicsAt 0 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 0 0 := by
  simp [DynamicsAt]

example : ‖deriv (fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin 3))) 0 - (-e₁)‖ = 1 := by
  have h : DynamicsAt (fun x => -x) 2 2 (fun _ => e₁) (fun _ => 0) burnMass 0 2 e₁ := by
    refine ⟨by norm_num, by norm_num, by norm_num [burnMass], by norm_num [Set.mem_Icc],
      by simp [EuclideanSpace.single], hasDerivAt_const _ _, ?_, ?_⟩
    · norm_num [burnMass]
      exact hasDerivAt_const _ _
    · convert hasDerivAt_burnMass 0 using 1
      norm_num
  simpa only [burnMass, sub_zero, div_self (two_ne_zero : (2 : ℝ) ≠ 0)] using
    h.norm_acceleration_sub_gravity

end PhyslibExtTest.Mechanics.BoundedThrust
