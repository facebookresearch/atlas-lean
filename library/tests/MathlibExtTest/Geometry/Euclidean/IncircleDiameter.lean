/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.IncircleDiameter
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.NormNum

open EuclideanGeometry

namespace MathlibExtTest.IncircleDiameter

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The reflection of the touchpoint on `BC` in the incenter is diametrically opposite it on the
incircle, so the hypothesis on `E` can be met in every triangle. -/
example (t : Affine.Triangle ℝ P) :
    t.insphere.IsDiameter (t.touchpoint ∅ 0)
      (Equiv.pointReflection t.incenter (t.touchpoint ∅ 0)) :=
  Sphere.isDiameter_iff_left_mem_and_pointReflection_center_left.2
    ⟨t.touchpoint_mem_insphere 0, by rw [Affine.Simplex.insphere_center]⟩

/-- The line from `A` through the reflection `E` of the touchpoint `D` in the incenter contains
the excircle touchpoint `F`, and `E` is not `A`. -/
example [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) :
    let E := Equiv.pointReflection t.incenter (t.touchpoint ∅ 0)
    E ≠ t.points 0 ∧ t.touchpoint {0} 0 ∈ line[ℝ, t.points 0, E] := by
  intro E
  have hE : t.insphere.IsDiameter (t.touchpoint ∅ 0) E :=
    Sphere.isDiameter_iff_left_mem_and_pointReflection_center_left.2
      ⟨t.touchpoint_mem_insphere 0, by rw [Affine.Simplex.insphere_center]⟩
  obtain ⟨hEA, hinter, -⟩ := t.incircle_diameter_through_touchpoint hE
  have hF : t.touchpoint {0} 0 ∈
      (line[ℝ, t.points 0, E] : Set P) ∩ line[ℝ, t.points 1, t.points 2] :=
    hinter ▸ Set.mem_singleton _
  exact ⟨hEA, hF.1⟩

/-- A point on both the line `AE` and the line `BC` is the excircle touchpoint `F`. -/
example [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) {E X : P}
    (hE : t.insphere.IsDiameter (t.touchpoint ∅ 0) E) (h₁ : X ∈ line[ℝ, t.points 0, E])
    (h₂ : X ∈ line[ℝ, t.points 1, t.points 2]) :
    X = t.touchpoint {0} 0 := by
  have hX : X ∈ (line[ℝ, t.points 0, E] : Set P) ∩ line[ℝ, t.points 1, t.points 2] := ⟨h₁, h₂⟩
  rw [(t.incircle_diameter_through_touchpoint hE).2.1] at hX
  exact hX

/-- The two touchpoints on `BC` are symmetric about its midpoint: $|BD| + |BF| = |BC|$. -/
example [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) {E : P}
    (hE : t.insphere.IsDiameter (t.touchpoint ∅ 0) E) :
    dist (t.points 1) (t.touchpoint ∅ 0) + dist (t.points 1) (t.touchpoint {0} 0) =
      dist (t.points 1) (t.points 2) := by
  have hS : Sbtw ℝ (t.points 1) (t.touchpoint {0} 0) (t.points 2) :=
    t.sbtw_touchpoint_singleton (by decide) (by decide) (by decide)
  rw [(t.incircle_diameter_through_touchpoint hE).2.2, dist_comm (t.points 2), add_comm]
  exact hS.wbtw.dist_add_dist

/-- With side lengths $a = 5$, $b = 4$, $c = 3$, the excircle touchpoint is at distance
$s - b = 2$ from `C`. -/
example [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) {E : P}
    (hE : t.insphere.IsDiameter (t.touchpoint ∅ 0) E) (ha : dist (t.points 1) (t.points 2) = 5)
    (hb : dist (t.points 2) (t.points 0) = 4) (hc : dist (t.points 0) (t.points 1) = 3) :
    dist (t.points 2) (t.touchpoint {0} 0) = 2 := by
  rw [← (t.incircle_diameter_through_touchpoint hE).2.2,
    t.dist_touchpoint_eq_semiperimeter_sub 1 0 (by decide), Fin.sum_univ_three]
  change (dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
    dist (t.points 0) (t.points 1)) / 2 - dist (t.points 2) (t.points 0) = 2
  norm_num [ha, hb, hc]

end MathlibExtTest.IncircleDiameter
