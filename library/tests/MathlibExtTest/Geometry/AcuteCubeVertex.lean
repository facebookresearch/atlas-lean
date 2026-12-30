/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AcuteCubeVertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open EuclideanGeometry Real

local notation "E" => EuclideanSpace ℝ (Fin 3)

-- The first nonvacuous dimension: adjacent corners of the square make a right angle
-- at v. After the perturbation all three angles must be acute.
example {ε : ℝ} (hε : 0 < ε) :
    let v : E := !₂[0, 1, 1]
    let y : E := !₂[0, -1, 1]
    let z : E := !₂[0, 1, -1]
    ∃ p : E, dist p v ≤ ε ∧ ∠ y p z < π / 2 ∧ ∠ p y z < π / 2 ∧ ∠ p z y < π / 2 := by
  intro v y z
  let V := {x : E | x 0 = 0 ∧ ∀ i : Fin 2, x i.succ = 1 ∨ x i.succ = -1}
  have hv : v ∈ V := by refine ⟨rfl, ?_⟩; intro i; fin_cases i <;> exact Or.inl rfl
  have hy : y ∈ V := by refine ⟨rfl, ?_⟩; intro i; fin_cases i <;> first | left; rfl | right; rfl
  have hz : z ∈ V := by refine ⟨rfl, ?_⟩; intro i; fin_cases i <;> first | left; rfl | right; rfl
  have hyv : y ≠ v := by
    intro h
    have he : (-1 : ℝ) = 1 := congrArg (fun x : E => x 1) h
    norm_num at he
  have hzv : z ≠ v := by
    intro h
    have he : (-1 : ℝ) = 1 := congrArg (fun x : E => x 2) h
    norm_num at he
  have hyz : y ≠ z := by
    intro h
    have he : (-1 : ℝ) = 1 := congrArg (fun x : E => x 1) h
    norm_num at he
  obtain ⟨p, hp, h⟩ := exists_acute_cube_vertex_perturbation (n := 2) zero_lt_one
    AffineIsometry.id (V := V) (by simp [V]) hv hε
  exact ⟨p, hp, h y ⟨hy, hyv⟩ z ⟨hz, hzv⟩ hyz⟩
