/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ConvexPolygonDistinctDistances

/-! # Boundary cases of the convex polygon distance bound -/

open Finset MathlibExt.Geometry.ConvexPolygonDistinctDistancesErdosProblem93Wanted

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- The statement includes configurations too small to have a diameter.
example : #(∅ : Finset Plane) / 2 ≤ distinctDistances (∅ : Finset Plane) :=
  convexPositionDistinctDistances_holds _ (Subsingleton.convexIndependent _)

-- At two points the bound is sharp, with no choice of orientation required.
open Classical in
example (a b : Plane) (hab : a ≠ b) : distinctDistances {a, b} = 1 := by
  have hp : ConvexIndependent ℝ (fun x : ↥({a, b} : Finset Plane) ↦ (x : Plane)) := by
    apply convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
    simp only [coe_insert, coe_singleton, Set.forall_mem_insert, Set.forall_mem_singleton]
    simp [hab, hab.symm]
  have lower := convexPositionDistinctDistances_holds _ hp
  have upper : distanceSet {a, b} ⊆ {dist a b} := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    simp only [mem_offDiag, mem_insert, mem_singleton] at hxy ⊢
    grind [dist_comm]
  have h := card_le_card upper
  simp [hab] at lower h
  exact le_antisymm h lower

-- In particular four or five vertices already rule out a single common distance.
example (A : Finset Plane) (hA : ConvexIndependent ℝ (fun x : A ↦ (x : Plane)))
    (h : 4 ≤ #A) : ∃ u ∈ distanceSet A, ∃ v ∈ distanceSet A, u ≠ v := by
  apply one_lt_card.mp
  exact lt_of_lt_of_le (by omega : 1 < #A / 2) (convexPositionDistinctDistances_holds A hA)
