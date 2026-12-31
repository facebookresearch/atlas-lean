/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.RightHingeConstraints

/-!
# Right-hinge checks for a unit beam

Test end displacement, curvature and the degenerate cases of the coefficient calculation.

## i. Overview

At a half turn of the sine over the beam the first mode survives. At a quarter turn
one can cancel displacement using the exponential term, but the curvature remains.

## ii. Key results

* The examples distinguish the two boundary conditions and check both zero cases.

## iii. Table of contents

* A. The first sine mode and a cancellation at the endpoint
* B. Zero coefficients and zero wavenumber

## iv. References

* `PhyslibExt.Elasticity.RightHingeConstraints`
-/

open BeamModes Real

/-! ## A. The first sine mode and a cancellation at the endpoint -/

-- The first sine mode satisfies both conditions and has unit midpoint displacement.
example : sin π = 0 ∧ iteratedDeriv 2 (fun x : ℝ => sin (π * x)) 1 = 0 ∧
    sin (π / 2) = 1 := by
  refine ⟨sin_pi, ?_, sin_pi_div_two⟩
  simpa [beamMode, PNat.one_coe] using (beamMode_curvature_zero 1 (L := 1) one_ne_zero 0 0).2

-- With A = 1 and ω = π/2 one can enforce X(1) = 0 alone.
example : ∃ C : ℝ, exp (π / 2) - exp (-(π / 2)) + C * sin (π / 2) = 0 ∧
    iteratedDeriv 2 (fun x : ℝ => exp (π / 2 * x) - exp (-(π / 2 * x)) +
      C * sin (π / 2 * x)) 1 ≠ 0 := by
  let C := -(exp (π / 2) - exp (-(π / 2)))
  have hv : exp (π / 2) - exp (-(π / 2)) + C * sin (π / 2) = 0 := by simp [C]
  refine ⟨C, hv, fun h₂ => ?_⟩
  have h := rightHinge_constraints (A := 1) (C := C) pi_div_two_pos
    (by simpa only [one_mul] using hv) (by simpa only [one_mul] using h₂)
  exact one_ne_zero h.1

/-! ## B. Zero coefficients and zero wavenumber -/

-- Both conditions are compatible with a nonzero endpoint sine when A = C = 0.
example : ∃ A C : ℝ, A * (exp (π / 2) - exp (-(π / 2))) + C * sin (π / 2) = 0 ∧
    iteratedDeriv 2 (fun x : ℝ => A * (exp (π / 2 * x) - exp (-(π / 2 * x))) +
      C * sin (π / 2 * x)) 1 = 0 ∧ sin (π / 2) ≠ 0 := by
  refine ⟨0, 0, ?_⟩
  simp

-- At zero wavenumber even A = 1 gives the zero profile.
example : ∃ A : ℝ, A ≠ 0 ∧ A * (exp 0 - exp (-0)) = 0 ∧
    iteratedDeriv 2 (fun x : ℝ => A * (exp (0 * x) - exp (-(0 * x)))) 1 = 0 :=
  ⟨1, one_ne_zero, by simp, by simp⟩
