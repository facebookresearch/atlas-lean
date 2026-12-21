/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.IncircleTangentLengths
import MathlibExt.Geometry.GergonnePoint
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped Affine BigOperators

namespace MathlibExtTest.Geometry.GergonnePoint

/-- The Gergonne point lies on all three contact cevians, in the closed interior, and differs
from every vertex. -/
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) :
    ∃ G_e : P, (∀ i : Fin 3, G_e ∈ line[ℝ, t.points i, t.touchpoint ∅ i]) ∧
      G_e ∈ t.closedInterior ∧ ∀ i, G_e ≠ t.points i := by
  obtain ⟨G_e, hline, hmem⟩ := Affine.Triangle.gergonne_point_exists t
  refine ⟨G_e, hline, t.interior_subset_closedInterior hmem, ?_⟩
  intro i h
  exact t.point_notMem_interior i (h ▸ hmem)

/-- On a triangle with side lengths `5`, `4`, `3`, the Gergonne point lies on all three
contact cevians in the closed interior, and the tangent length from vertex zero is `1`. -/
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P)
    (ha : dist (t.points 1) (t.points 2) = 5) (hb : dist (t.points 2) (t.points 0) = 4)
    (hc : dist (t.points 0) (t.points 1) = 3) :
    (∃ G_e : P, (∀ i : Fin 3, G_e ∈ line[ℝ, t.points i, t.touchpoint ∅ i]) ∧
      G_e ∈ t.closedInterior) ∧ dist (t.points 0) (t.touchpoint ∅ 1) = 1 := by
  have hs : (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) = 12 := by
    rw [Fin.sum_univ_three]
    change dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
      dist (t.points 0) (t.points 1) = _
    norm_num [ha, hb, hc]
  obtain ⟨G_e, hline, hmem⟩ := Affine.Triangle.gergonne_point_exists t
  refine ⟨⟨G_e, hline, t.interior_subset_closedInterior hmem⟩, ?_⟩
  rw [t.dist_touchpoint_eq_semiperimeter_sub 0 1 (by decide), hs]
  change (12 : ℝ) / 2 - dist (t.points 1) (t.points 2) = 1
  norm_num [ha]

end MathlibExtTest.Geometry.GergonnePoint
