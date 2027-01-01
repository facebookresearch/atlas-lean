/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem353IsoscelesTriangleHolds

/-!
# Isosceles triangles and trapezoids outside a disk

The area-one existence theorem gives an isosceles triangle whose vertices all have norm
larger than 100. Cyclically relabeling its vertices makes the two equal sides consecutive.

Sources:
- J. Koizumi, Isosceles trapezoids of unit area with vertices in sets of infinite planar measure,
  Proc. Amer. Math. Soc. 153 (2025), 4753–4758, Theorem 1. https://arxiv.org/abs/2501.01914
- T. F. Bloom, Erdős Problems, Problem #353. https://www.erdosproblems.com/353
-/

open EuclideanGeometry MeasureTheory Metric
open scoped EuclideanSpace

namespace MathlibExtTest.Geometry.ErdosProblem353IsoscelesTriangleHolds

example : ∃ a b c : ℝ², 100 < ‖a‖ ∧ 100 < ‖b‖ ∧ 100 < ‖c‖ ∧
    dist a b = dist b c ∧ volume (convexHull ℝ ({a, b, c} : Set ℝ²)) = 1 := by
  let A : Set ℝ² := (closedBall 0 100)ᶜ
  have hA : MeasurableSet A := measurableSet_closedBall.compl
  have hvol : volume A = ⊤ := by
    have hu : volume (Set.univ : Set ℝ²) = ⊤ := by
      exact measure_univ_of_isAddLeftInvariant volume
    simpa only [A, Set.compl_eq_univ_sdiff] using
      measure_sdiff_eq_top hu (measure_closedBall_lt_top (μ := volume) (x := (0 : ℝ²))
        (r := 100)).ne
  obtain ⟨a, ha, b, hb, c, hc, hi, hv⟩ :=
    MathlibExt.Geometry.ErdosProblem353Wanted.isoscelesTriangle_holds A hA hvol
  have ha' : 100 < ‖a‖ := by simpa only [A, Set.mem_compl_iff, Metric.mem_closedBall,
    dist_zero_right, not_le] using ha
  have hb' : 100 < ‖b‖ := by simpa only [A, Set.mem_compl_iff, Metric.mem_closedBall,
    dist_zero_right, not_le] using hb
  have hc' : 100 < ‖c‖ := by simpa only [A, Set.mem_compl_iff, Metric.mem_closedBall,
    dist_zero_right, not_le] using hc
  rcases hi with hi | hi | hi
  · exact ⟨a, b, c, ha', hb', hc', hi, hv⟩
  · refine ⟨b, c, a, hb', hc', ha', hi, ?_⟩
    rw [Set.pair_comm c a, Set.insert_comm b a]
    exact hv
  · refine ⟨c, a, b, hc', ha', hb', hi, ?_⟩
    rw [Set.insert_comm c a, Set.pair_comm c b]
    exact hv

-- Even deleting a finite-measure part of the plane cannot prevent the trapezoid.
example (S : Set ℝ²) (hS : MeasurableSet S) (hvol : volume S ≠ ⊤) :
    ∃ a ∉ S, ∃ b ∉ S, ∃ c ∉ S, ∃ d ∉ S, IsIsoscelesTrapezoid a b c d ∧
      volume (convexHull ℝ ({a, b, c, d} : Set ℝ²)) = 1 := by
  have hu : volume (Set.univ : Set ℝ²) = ⊤ := measure_univ_of_isAddLeftInvariant volume
  apply MathlibExt.Geometry.ErdosProblem353Wanted.conjecture_holds Sᶜ hS.compl
  simpa only [Set.compl_eq_univ_sdiff] using measure_sdiff_eq_top hu hvol

end MathlibExtTest.Geometry.ErdosProblem353IsoscelesTriangleHolds
