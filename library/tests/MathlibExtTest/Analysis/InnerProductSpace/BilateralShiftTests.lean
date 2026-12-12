/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BilateralShift

/-! Tests for the bilateral shift and its adjoint on impulses. -/

open lp

-- An impulse at `0` moves to `1` under the forward shift and to `-1` under the adjoint.
example : bilateralShift (𝕜 := ℂ) (G := ℂ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 1) =
    lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 1 :=
  bilateralShift_single 0 1

example : star (bilateralShift (𝕜 := ℂ) (G := ℂ)) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 1) =
    lp.single (E := fun _ : ℤ ↦ ℂ) 2 (-1) 1 :=
  adjoint_bilateralShift_single 0 1

example : (bilateralShift (𝕜 := ℂ) (G := ℂ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ))) 1 = 1 := by
  simp [bilateralShift_single]

example : (star (bilateralShift (𝕜 := ℂ) (G := ℂ)) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ))) (-1)
    = 1 := by
  simp [adjoint_bilateralShift_single]
