/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.SpaceFrameStiffness
import Mathlib.Tactic.NormNum

/-! # Space frame stiffness with four different rigidities -/

open LocalFrame Mechanics.EulerBernoulli

/-- With `EIy = 5`, `EIz = 7` and unit length, the `v` coupling is positive. Both `w`
rotation columns flip sign, while the two signs cancel between rotations. -/
example :
    let K := stiffness 2 3 5 7 1
    K (vθz 0) (vθz 1) = 42 ∧ K (wθy 0) (wθy 1) = -30 ∧
    K (wθy 0) (wθy 3) = -30 ∧ K (wθy 1) (wθy 3) = 10 := by
  intro K
  obtain ⟨_, _, _, hv, _, hw, _⟩ :=
    rules 2 3 5 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change K.submatrix vθz vθz 0 1 = _ ∧ _
  unfold K
  rw [hv, hw, hw, hw]
  norm_num [beamStiffness, signs]

/-- Axial and torsional end couplings are distinct, with no coupling between them. -/
example :
    let K := stiffness 2 3 5 7 1
    K (axial 0) (axial 1) = -2 ∧ K (twist 0) (twist 1) = -3 ∧ K (axial 0) (twist 1) = 0 := by
  intro K
  change axialStiffness 2 1 0 1 = _ ∧ axialStiffness 3 1 0 1 = _ ∧ (0 : ℝ) = 0
  norm_num [axialStiffness]
