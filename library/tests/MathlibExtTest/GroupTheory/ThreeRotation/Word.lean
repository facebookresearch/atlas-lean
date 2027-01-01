/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeRotation.Word
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open ThreeRotation Real QuaternionRotation

local notation "Axis" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 : Type)

-- The lift of a full turn lies in the rotation kernel.
example (x : Axis) : unitaryHomSpecialOrthogonalGroup (spin x π) = 1 := by
  rw [rotation_eq_one, vector_spin, sin_pi, zero_smul]

example (x : Axis) (a b c : ℝ) :
    FreeGroup.lift ![spin x a, spin x b, spin x c]
      ((FreeGroup.of 2)⁻¹ * FreeGroup.of 0) = spin x (a - c) := by
  rw [lift_spin]
  simp [weight, sub_eq_add_neg]
