/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem353RightAngledTriangleHolds

/-!
# Right-angled triangles outside a disk

The complement of a disk of radius 100 contains the vertices of a triangle of area one whose
right angle is at the first listed vertex.
-/

open EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanSpace

namespace MathlibExtTest.Geometry.ErdosProblem353RightAngledTriangleHolds

example : ∃ a b c : ℝ², 100 < ‖a‖ ∧ 100 < ‖b‖ ∧ 100 < ‖c‖ ∧
    ∠ b a c = Real.pi / 2 ∧ volume (convexHull ℝ ({a, b, c} : Set ℝ²)) = 1 := by
  have hball : volume (closedBall (0 : ℝ²) 100) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hvol : volume (closedBall (0 : ℝ²) 100)ᶜ = ⊤ := by
    rw [measure_compl measurableSet_closedBall hball, measure_univ_of_isAddLeftInvariant,
      ENNReal.top_sub hball]
  obtain ⟨a, ha, b, hb, c, hc, ⟨-, -, -, hangle⟩, harea⟩ :=
    MathlibExt.Geometry.ErdosProblem353Wanted.rightAngledTriangle_holds _
      measurableSet_closedBall.compl hvol
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at ha hb hc
  rcases hangle with h | h | h
  · exact ⟨a, b, c, ha, hb, hc, h, harea⟩
  · exact ⟨b, a, c, hb, ha, hc, h, by rwa [insert_comm]⟩
  · exact ⟨c, b, a, hc, hb, ha, h, by rwa [insert_comm, pair_comm, insert_comm]⟩

end MathlibExtTest.Geometry.ErdosProblem353RightAngledTriangleHolds
