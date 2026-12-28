/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.RationalSphereStep
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

-- The circle and three-sphere ambient dimensions used by the target.
example (p d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    p - (2 * t) • ((1 + t ^ 2 * ‖d‖ ^ 2)⁻¹ • ((t * ‖d‖ ^ 2) • p + d)) =
      Real.cos (2 * Real.arctan (t * ‖d‖)) • p -
        (Real.sin (2 * Real.arctan (t * ‖d‖)) / ‖d‖) • d :=
  NormedSpace.rational_sphere_step_eq_angular p d t

example (p d : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    p - (2 * t) • ((1 + t ^ 2 * ‖d‖ ^ 2)⁻¹ • ((t * ‖d‖ ^ 2) • p + d)) =
      Real.cos (2 * Real.arctan (t * ‖d‖)) • p -
        (Real.sin (2 * Real.arctan (t * ‖d‖)) / ‖d‖) • d :=
  NormedSpace.rational_sphere_step_eq_angular p d t

example (p : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    p - (2 * t) • ((1 + t ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)⁻¹ •
      ((t * ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ 2) • p + 0)) = p := by
  simp

#print axioms NormedSpace.rational_sphere_step_eq_angular
