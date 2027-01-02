/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.VertexFloodlights
import Mathlib.Tactic.NormNum

open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.VertexFloodlight
open MathlibExt.Geometry.PolygonTriangulation (IsPolygonRegion)

-- The same indentation gives a negative turn in either traversal order.
example : signedTurn ![(0, 0), (3, 0), (1, 1), (0, 3)] 2 < 0 ∧
    signedTurn ![(0, 3), (1, 1), (3, 0), (0, 0)] 1 < 0 := by
  norm_num [signedTurn, Fin.sum_univ_four, cross, finRotate_apply, finRotate_symm_apply]

private def up : ClosedHalfPlane := ⟨(0, -1), 0, by simp⟩
private def down : ClosedHalfPlane := ⟨(0, 1), 0, by simp⟩

-- The endpoints lie in the set and in the beam, but the midpoint is missing.
example : ¬ Illuminates {(0, 0), (2, 0)} up (0, 0) (2, 0) := by
  intro h
  have hm : ((1, 0) : ℝ × ℝ) ∈ ({(0, 0), (2, 0)} : Set (ℝ × ℝ)) :=
    h.2.2.2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  norm_num at hm

-- A triangle with the midpoint of its horizontal side listed as a vertex.
private def corners : Fin 4 → ℝ × ℝ := ![(-2, 0), (0, 0), (2, 0), (0, 2)]
private def triangle : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.2 ∧ x.1 + x.2 ≤ 2 ∧ x.2 - x.1 ≤ 2}

private theorem straight : signedTurn corners 1 = 0 := by
  norm_num [signedTurn, corners, cross, finRotate_apply, finRotate_symm_apply]

example : 0 < signedTurn corners 2 := by
  norm_num [signedTurn, corners, Fin.sum_univ_four, cross, finRotate_apply, finRotate_symm_apply]

private theorem faces_up (h : IsPolygonRegion corners triangle) :
    IsInwardFacing corners triangle 1 up := by
  apply (isInwardFacing_iff_of_signedTurn_eq_zero _ _ _ _ h (by
    norm_num [corners, up, ClosedHalfPlane.boundary, ClosedHalfPlane.value]) straight).mpr
  refine ⟨1, zero_lt_one, ?_⟩
  ext x
  simp [up, ClosedHalfPlane.carrier, ClosedHalfPlane.value, triangle, corners, dist2]
  intro hd _
  constructor
  · nlinarith [sq_nonneg (x.1 - x.2)]
  · nlinarith [sq_nonneg (x.1 + x.2)]

example : ¬ IsInwardFacing corners triangle 1 down := by
  intro h
  have he := carrier_eq_of_signedTurn_eq_zero _ _ _ _ straight h (faces_up h.1)
  have ht : ((0, 1) : ℝ × ℝ) ∈ down.carrier := by
    rw [he]
    norm_num [up, ClosedHalfPlane.carrier, ClosedHalfPlane.value]
  norm_num [down, ClosedHalfPlane.carrier, ClosedHalfPlane.value] at ht

-- The closed edges are included in the beam.
private theorem reaches_triangle (p : ℝ × ℝ) (hp : p ∈ triangle) :
    Illuminates triangle up (0, 0) p := by
  refine ⟨by norm_num [up, ClosedHalfPlane.boundary, ClosedHalfPlane.value], hp, ?_, ?_⟩
  · simpa [up, ClosedHalfPlane.carrier, ClosedHalfPlane.value] using hp.1
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp [triangle]
    exact ⟨mul_nonneg hb hp.1, by nlinarith [mul_le_mul_of_nonneg_left hp.2.1 hb],
      by nlinarith [mul_le_mul_of_nonneg_left hp.2.2 hb]⟩

-- One light at the straight vertex reaches even the other two sides.
example (h : IsPolygonRegion corners triangle) :
    IsEdgeAligned corners triangle 1 up ∧
    IlluminatesPolygon corners triangle (fun i => if i = 1 then some up else none) := by
  refine ⟨⟨faces_up h, by simp [straight]⟩, h, ?_, ?_⟩
  · intro i H hi
    dsimp only at hi
    split at hi
    · obtain rfl := Option.some.inj hi
      subst i
      exact faces_up h
    · contradiction
  · exact fun p hp => ⟨1, up, by simp, reaches_triangle p hp⟩
