/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.ShiftCoordinates

open MathlibExt.NumberTheory.PrimeClusters Finset

-- A centered table has zero mean before excluding any shifts.
example (A : Finset (Fin 3)) : localMean 7 ∅ (shiftFactor 7 A) = 0 := by
  simp [localMean_shiftFactor]

-- The excluded slot has the constant value 1/p on the remaining residues.
example : localMean 5 {true} (shiftFactor 5 {true}) = 1 / 5 := by
  simp [localMean_shiftFactor]

-- The covariance for distinct forbidden classes is negative.
example : localMean 5 ∅ (fun x ↦ shiftFactor 5 {true} x * shiftFactor 5 {false} x) =
    -(1 / 25) := by
  rw [localMean_mul_shiftFactor]
  norm_num

-- On a conditioned slot the two sides contribute separately to the linear term.
example : jointRate 17 {true} {true} {true} = 2 / 17 := by
  norm_num [jointRate]
