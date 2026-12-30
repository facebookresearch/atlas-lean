/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.BoxWinding
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

-- The mixed partials cancel for a nonlinear coordinate on a square.
example :
    let f := fun x : Coord 2 => fun _ : Fin 1 => x 0 * x 1
    let g := fun _ : Coord 2 => (1 : ℝ)
    let ρ := fun _ : Coord 1 => (1 : ℝ)
    face 0 1 ρ f g 0 1 - face 0 1 ρ f g 0 0 =
      face 0 1 ρ f g 1 1 - face 0 1 ρ f g 1 0 := by
  apply two_faces (n := 0) 0 1 (fun _ => zero_le_one)
  · fun_prop
  · intro x _
    fun_prop
  · intro x _
    fun_prop
  · simp
  · exact fun i => Fin.elim0 i

-- The parameter endpoints agree for a quadratic with equal values at 0 and 1.
example (ρ : Coord 1 → ℝ) (hρ : Differentiable ℝ ρ) :
    let f := fun x : Coord 2 => fun _ : Fin 1 => x 0 * x 1 * (1 - x 1)
    let g := fun _ : Coord 2 => (1 : ℝ)
    face 0 1 ρ f g 0 1 = face 0 1 ρ f g 0 0 := by
  apply periodic_mass (n := 0) 0 1 (fun _ => zero_le_one) _ _ _ hρ
  · intro x _
    fun_prop
  · intro x _
    fun_prop
  · simp
  · exact fun i => Fin.elim0 i
  · ext x i
    simp [slice]
  · rfl
