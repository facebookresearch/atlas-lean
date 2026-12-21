/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.VoronoiConvexHull
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic

/-!
# Tests for unbounded Voronoi cells and the convex hull

* Four sites $(0, 0)$, $(1, 0)$, $(2, 0)$ and $(1, 5)$: the cell of $(1, 0)$ contains every point
  $(1, -t)$ with $t \ge 0$, so it is unbounded, and the theorem puts $(1, 0)$, which is not a
  vertex of the hull, on the boundary of the hull.
* Two sites are collinear, so both cells are unbounded.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Set Bornology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_point (x y a b : ℝ) :
    dist (point x y) (point a b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, point, Real.dist_eq, sq_abs]

private noncomputable def fourSites : Fin 4 ↪ Plane where
  toFun := ![point 0 0, point 1 0, point 2 0, point 1 5]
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

@[simp] private theorem fourSites_zero : fourSites 0 = point 0 0 := rfl
@[simp] private theorem fourSites_one : fourSites 1 = point 1 0 := rfl
@[simp] private theorem fourSites_two : fourSites 2 = point 2 0 := rfl
@[simp] private theorem fourSites_three : fourSites 3 = point 1 5 := rfl

private theorem two_le_four : 2 ≤ 4 := by decide

-- The cell of `(1, 0)` contains the downward ray from it.
private theorem point_mem_cell_one {t : ℝ} (ht : 0 ≤ t) :
    point 1 (-t) ∈ voronoiDiagram fourSites two_le_four 1 := by
  rw [mem_voronoiDiagram_iff]
  intro j
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  fin_cases j <;> norm_num [dist_sq_point]
  nlinarith

private theorem not_isBounded_cell_one : ¬ IsBounded (voronoiDiagram fourSites two_le_four 1) := by
  intro hb
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (point 1 0)).mp hb
  have h := hr (point_mem_cell_one (t := |r| + 1) (by positivity))
  rw [Metric.mem_closedBall] at h
  have hd : dist (point 1 (-(|r| + 1))) (point 1 0) ^ 2 = (|r| + 1) ^ 2 := by
    rw [dist_sq_point]
    ring
  have hd' : dist (point 1 (-(|r| + 1))) (point 1 0) = |r| + 1 :=
    (sq_eq_sq₀ dist_nonneg (by positivity)).mp hd
  linarith [le_abs_self r]

-- So `(1, 0)`, inside the bottom edge of the hull, lies on the boundary of the hull.
example : point 1 0 ∈ frontier (convexHull ℝ (range fourSites)) :=
  ((not_isBounded_voronoiDiagram_iff_mem_frontier_convexHull (hn := two_le_four)).1 1).1
    not_isBounded_cell_one

private noncomputable def twoSites : Fin 2 ↪ Plane where
  toFun := ![point 0 0, point 2 0]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exfalso
        have h' := congrArg (fun z : Plane => z 0) h
        norm_num [point] at h'

-- Two sites are collinear, so both cells are unbounded.
example (i : Fin 2) : ¬ IsBounded (voronoiDiagram twoSites le_rfl i) := by
  have hrange : range twoSites = {point 0 0, point 2 0} := by
    ext x
    simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have hcol : Collinear ℝ (range twoSites) := by
    rw [hrange]
    exact collinear_pair ℝ _ _
  exact ((not_isBounded_voronoiDiagram_iff_mem_frontier_convexHull (hn := le_rfl)).2 hcol).2.2 i

end Cslib.Algorithms.Lean.Geometry
