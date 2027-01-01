/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.PointVortexVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Point-vortex velocity checks

Check orientation, translation of the center and the Euclidean denominator.

## i. Overview

At unit distance to the right of the center, circulation $2\pi$ gives upward unit velocity.
For the displacement $(3,4)$ the squared radius is $25$ and reversing circulation reverses
both velocity components.

## ii. Key results

Concrete examples evaluate the velocity for both signs of the circulation.

## iii. Table of contents

- A. Orientation and distance

## iv. References

- `PhyslibExt.FluidDynamics.PointVortexVelocity`
-/

open FluidDynamics.PointVortex Real

/-! ## A. Orientation and distance -/

/-- A positive vortex at the origin induces upward velocity on the positive horizontal axis. -/
example : velocity (2 * π) (by positivity) (1, 0) (0, 0) (by norm_num) = (0, 1) := by
  simp [velocity]

/-- A translated vortex and a non-axis-aligned displacement test the squared radius. -/
example : velocity (2 * π) (by positivity) (4, 6) (1, 2) (by norm_num) = (-4 / 25, 3 / 25) := by
  ext <;> norm_num [velocity] <;> field_simp

/-- The same displacement gives clockwise motion when circulation is negative. -/
example : velocity (-(2 * π)) (neg_ne_zero.mpr (by positivity)) (4, 6) (1, 2) (by norm_num) =
    (4 / 25, -3 / 25) := by
  ext <;> norm_num [velocity] <;> field_simp
