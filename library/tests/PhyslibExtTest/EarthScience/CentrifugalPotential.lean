/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.CentrifugalPotential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Centrifugal potential checks

Concrete flows that satisfy the hypotheses of
`EarthScience.rotating_euler_centrifugal_potential`, and the direction of the centrifugal
acceleration.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. A fluid at rest in the inertial frame
- B. A fluid at rest in the rotating axes
- C. Rotation about the third axis

## iv. References

- `PhyslibExt.EarthScience.CentrifugalPotential`
-/

open EuclideanSpace (cross)
open scoped Gradient

/-!
## A. A fluid at rest in the inertial frame
-/

/-- Without pressure gradient and gravity, a fluid at rest in the inertial frame has the relative
velocity `-Ω × x`. In the rotating axes, its acceleration and the Coriolis term add up to the
centrifugal acceleration. -/
private lemma rest_in_inertial_frame (Ω : EuclideanSpace ℝ (Fin 3)) :
    (∀ x, HasGradientAt (fun y => ‖cross Ω y‖ ^ 2 / 2) (-cross Ω (cross Ω x)) x) ∧
      ∀ x, fderiv ℝ (fun y => -cross Ω y) x (-cross Ω x) + 2 • cross Ω (-cross Ω x) =
        -cross Ω (cross Ω x) := by
  have hu : ContDiff ℝ 1
      (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3)) (_ : ℝ) => -cross Ω y) :=
    ((cross Ω).toContinuousLinearMap.contDiff.comp contDiff_fst).neg
  have h := EarthScience.rotating_euler_centrifugal_potential isOpen_univ isOpen_univ Ω
    (u := fun y _ => -cross Ω y) (aI := 0) (p := 0) (ρ := 1) (Ψ := 0) hu.contDiffOn
    contDiffOn_const contDiffOn_const contDiffOn_const (by simp) (by simp [gradient])
    (by simp [-EuclideanSpace.cross_anticomm])
  refine ⟨h.1, fun x => ?_⟩
  simpa [gradient, -EuclideanSpace.cross_anticomm] using (h.2 x trivial 0 trivial).1

/-!
## B. A fluid at rest in the rotating axes
-/

/-- A fluid of density `1` at rest in the rotating axes, without gravity, whose pressure is
`‖Ω × x‖² / 2`: the pressure gradient balances the gradient of the geopotential. -/
example (Ω x : EuclideanSpace ℝ (Fin 3)) :
    0 = -∇ (fun y => ‖cross Ω y‖ ^ 2 / 2) x - ∇ (fun y => 0 - ‖cross Ω y‖ ^ 2 / 2) x := by
  have hgrad (y : EuclideanSpace ℝ (Fin 3)) := ((rest_in_inertial_frame Ω).1 y).gradient
  have hp : ContDiff ℝ 1
      (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3)) (_ : ℝ) => ‖cross Ω y‖ ^ 2 / 2) :=
    (((cross Ω).toContinuousLinearMap.contDiff.comp contDiff_fst).norm_sq ℝ).div_const 2
  have h := EarthScience.rotating_euler_centrifugal_potential isOpen_univ isOpen_univ Ω
    (u := 0) (aI := fun y _ => cross Ω (cross Ω y)) (p := fun y _ => ‖cross Ω y‖ ^ 2 / 2)
    (ρ := 1) (Ψ := 0) contDiffOn_const hp.contDiffOn contDiffOn_const contDiffOn_const (by simp)
    (fun y _ _ _ => by simp [hgrad, -EuclideanSpace.cross_anticomm]) (by simp)
  simpa using (h.2 x trivial 0 trivial).2

/-!
## C. Rotation about the third axis
-/

/-- For `Ω = (0, 0, 1)`, the centrifugal potential at `(a, b, c)` is `(a² + b²) / 2`. -/
example (a b c : ℝ) : ‖cross !₂[0, 0, 1] !₂[a, b, c]‖ ^ 2 / 2 = (a ^ 2 + b ^ 2) / 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cross_apply, add_comm]

/-- For `Ω = (0, 0, 1)`, the gradient of the centrifugal potential at `(a, b, c)` is `(a, b, 0)`,
which points away from the axis. -/
example (a b c : ℝ) :
    ∇ (fun y => ‖cross !₂[0, 0, 1] y‖ ^ 2 / 2) !₂[a, b, c] = !₂[a, b, 0] := by
  rw [((rest_in_inertial_frame _).1 _).gradient]
  ext i
  fin_cases i <;> simp [cross_apply]
