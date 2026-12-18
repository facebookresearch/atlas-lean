/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.VoronoiCharacterizations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the characterizations of the Voronoi diagram

The sites `(0, 0)`, `(2, 0)` and `(0, 2)`:

* the lifted plane of `(2, 0)` has height `0` above `(1, 0)`, one below the paraboloid;
* `(1, 0)` lies on the open edge of the first two sites, so exactly their two lifted planes attain
  the upper envelope there;
* the largest empty circle centred at `(1, 0)` has radius `1` and passes through exactly the
  first two sites, so `(1, 0)` is in the relative interior of their closed edge;
* `(1, 1)` is a Voronoi vertex, so its empty circle passes through all three sites and at least
  three lifted planes attain the envelope there; it lies on the closed edge of the first two
  sites but not in its relative interior.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.VoronoiCharacterizationsTest

open Cslib.Algorithms.Lean.Geometry Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_point (x y a b : ℝ) :
    dist (point x y) (point a b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, point, Real.dist_eq, sq_abs]

private noncomputable def threeSites : Fin 3 ↪ Plane where
  toFun := ![point 0 0, point 2 0, point 0 2]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exfalso
        have h' := congrArg (fun z : Plane => z 0) h
        norm_num [point] at h'
        done
      | exfalso
        have h' := congrArg (fun z : Plane => z 1) h
        norm_num [point] at h'

@[simp] private theorem threeSites_zero : threeSites 0 = point 0 0 := rfl
@[simp] private theorem threeSites_one : threeSites 1 = point 2 0 := rfl
@[simp] private theorem threeSites_two : threeSites 2 = point 0 2 := rfl

private theorem two_le_three : 2 ≤ 3 := by decide

private theorem dist_eq_of_sq {x y a b r : ℝ} (hr : 0 ≤ r)
    (h : (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2) : dist (point x y) (point a b) = r := by
  rw [← sq_eq_sq₀ dist_nonneg hr, dist_sq_point, h]

-- The lifted plane of `(2, 0)` above `(1, 0)`, and the vertical distance to it.
example : liftedPlane (point 2 0) (point 1 0) = 0 ∧
    ‖point 1 0‖ ^ 2 - liftedPlane (point 2 0) (point 1 0) = ‖point 1 0 - point 2 0‖ ^ 2 := by
  refine ⟨?_, (voronoiDiagram_eq_projection_upperEnvelope (sites := threeSites)
    (hn := two_le_three)).1 _ _⟩
  simp [liftedPlane, point, EuclideanSpace.norm_eq, Fin.sum_univ_two, inner]
  norm_num

private theorem mem_edge : point 1 0 ∈ voronoiEdge threeSites two_le_three 0 1 := by
  rw [mem_voronoiEdge_iff]
  refine ⟨by decide, ?_, fun k hk0 hk1 => ?_⟩
  · simp only [threeSites_zero, threeSites_one]
    rw [dist_eq_of_sq zero_le_one (by norm_num : ((1 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2),
      dist_eq_of_sq zero_le_one (by norm_num : ((1 : ℝ) - 2) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2)]
  · have hk : k = 2 := by fin_cases k <;> simp_all
    subst hk
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    simp only [threeSites_zero, threeSites_two, dist_sq_point]
    norm_num

-- Exactly the lifted planes of the first two sites attain the envelope above `(1, 0)`.
example : {k | liftedPlane (threeSites k) (point 1 0) = liftedEnvelope threeSites (point 1 0)} =
    {0, 1} := by
  have h := (voronoiDiagram_eq_projection_upperEnvelope (sites := threeSites)
    (hn := two_le_three)).2.2.2.1 0 1
  have hm := mem_edge
  rw [← h] at hm
  exact hm.2

-- The empty circle centred at `(1, 0)` has radius `1`.
private theorem emptyCircleRadius_one_zero : emptyCircleRadius threeSites (point 1 0) = 1 := by
  refine ((voronoi_emptyCircle (sites := threeSites) (hn := two_le_three)
    (point 1 0)).1).unique ⟨fun k hk => ?_, fun ρ hρ => ?_⟩
  · rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg zero_le_one] at hk
    fin_cases k <;> simp [dist_sq_point] at hk <;> norm_num at hk
  · have h := hρ 0
    rw [Metric.mem_ball, not_lt, dist_comm, threeSites_zero,
      dist_eq_of_sq zero_le_one (by norm_num : ((1 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2)] at h
    exact h

-- `(1, 0)` is in the relative interior of the closed edge of the first two sites.
example : point 1 0 ∈ intrinsicInterior ℝ (voronoiClosedEdge threeSites two_le_three 0 1) := by
  rw [((voronoi_emptyCircle (sites := threeSites) (hn := two_le_three) (point 1 0)).2.2.2.1 0 1),
    emptyCircleRadius_one_zero]
  refine ⟨by decide, ?_⟩
  have h0 : dist (point 0 0) (point 1 0) = 1 := by
    rw [dist_comm]
    exact dist_eq_of_sq zero_le_one (by norm_num)
  have h1 : dist (point 2 0) (point 1 0) = 1 := by
    rw [dist_comm]
    exact dist_eq_of_sq zero_le_one (by norm_num)
  have h2 : dist (point 0 2) (point 1 0) ≠ 1 := by
    intro h
    have h' := congrArg (· ^ 2) h
    simp only [dist_comm (point 0 2), dist_sq_point] at h'
    norm_num at h'
  ext k
  rw [mem_ofPred_eq, Metric.mem_sphere, mem_insert_iff, mem_singleton_iff]
  fin_cases k
  · change dist (point 0 0) (point 1 0) = 1 ↔ (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1
    rw [h0]
    simp
  · change dist (point 2 0) (point 1 0) = 1 ↔ (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1
    rw [h1]
    simp
  · change dist (point 0 2) (point 1 0) = 1 ↔ (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1
    simp only [h2, false_iff]
    decide

private theorem mem_vertices : point 1 1 ∈ voronoiVertices threeSites two_le_three := by
  rw [mem_voronoiVertices_iff]
  refine ⟨0, 1, 2, ?_, ?_, ?_, by decide, by decide, by decide⟩ <;>
    rw [mem_voronoiDiagram_iff] <;> intro j <;> rw [← sq_le_sq₀ dist_nonneg dist_nonneg] <;>
    fin_cases j <;> norm_num [dist_sq_point]

-- At the vertex `(1, 1)`, at least three lifted planes attain the envelope, and the empty circle
-- passes through three sites.
example : 3 ≤ {k | liftedPlane (threeSites k) (point 1 1) =
      liftedEnvelope threeSites (point 1 1)}.ncard ∧
    3 ≤ {k | threeSites k ∈ Metric.sphere (point 1 1)
      (emptyCircleRadius threeSites (point 1 1))}.ncard := by
  refine ⟨?_, (voronoi_emptyCircle (sites := threeSites) (hn := two_le_three)
    (point 1 1)).2.2.1.1 mem_vertices⟩
  have h := (voronoiDiagram_eq_projection_upperEnvelope (sites := threeSites)
    (hn := two_le_three)).2.2.2.2
  have hm := mem_vertices
  rw [← h] at hm
  exact hm

-- The vertex `(1, 1)` is not in the relative interior of the closed edge of the first two
-- sites: three sites lie on its empty circle.
example : point 1 1 ∉ intrinsicInterior ℝ (voronoiClosedEdge threeSites two_le_three 0 1) := by
  have hc := voronoi_emptyCircle (sites := threeSites) (hn := two_le_three) (point 1 1)
  rw [hc.2.2.2.1 0 1]
  rintro ⟨-, h⟩
  have h3 := hc.2.2.1.1 mem_vertices
  rw [h, ncard_pair (by decide)] at h3
  omega

end Cslib.Algorithms.Lean.Geometry.VoronoiCharacterizationsTest
