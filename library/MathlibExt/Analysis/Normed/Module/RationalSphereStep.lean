/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational sphere steps in angular coordinates

This module proves the vector identity between a rational step and its
trigonometric expression, with angle twice the arctangent of the step parameter
times the norm of the direction. The proof also covers a zero direction.
-/

@[expose] public noncomputable section

namespace NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A rational vector step equals the corresponding trigonometric expression.
The identity includes the zero direction and all real step parameters. -/
lemma rational_sphere_step_eq_angular (p d : V) (t : ℝ) :
    p - (2 * t) • ((1 + t ^ 2 * ‖d‖ ^ 2)⁻¹ • ((t * ‖d‖ ^ 2) • p + d)) =
      Real.cos (2 * Real.arctan (t * ‖d‖)) • p -
        (Real.sin (2 * Real.arctan (t * ‖d‖)) / ‖d‖) • d := by
  by_cases hd : d = 0
  · subst d
    simp
  have hnorm : ‖d‖ ≠ 0 := fun h ↦ hd (norm_eq_zero.mp h)
  have hcos (x : ℝ) :
      Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have hsin (x : ℝ) :
      Real.sin (2 * Real.arctan x) = (2 * x) / (1 + x ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsqrt : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    calc
      2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) =
          (2 * x) / Real.sqrt (1 + x ^ 2) ^ 2 := by
            field_simp [hsqrt]
      _ = (2 * x) / (1 + x ^ 2) := by rw [Real.sq_sqrt (by positivity)]
  have hc : Real.cos (2 * Real.arctan (t * ‖d‖)) =
      1 - 2 * t ^ 2 * ‖d‖ ^ 2 / (1 + t ^ 2 * ‖d‖ ^ 2) := by
    rw [hcos]
    field_simp
    ring
  have hs : Real.sin (2 * Real.arctan (t * ‖d‖)) / ‖d‖ =
      2 * t / (1 + t ^ 2 * ‖d‖ ^ 2) := by
    rw [hsin]
    field_simp [hnorm]
  rw [hc, hs]
  simp only [div_eq_mul_inv]
  module

end NormedSpace

