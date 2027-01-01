/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.PlanarPathNull

open PlanarCurve Set MeasureTheory

-- A curved, nonconstant arc, not just a line in the plane.
example : volume ((fun t : ℝ => (t, t ^ 2)) '' Icc 0 2) = 0 :=
  volume_image_eq_zero_of_differentiableOn (by fun_prop)

-- A path with a corner where its two segments meet.
example : volume (range ((Path.segment ((0,0) : ℝ × ℝ) (1,0)).trans
    (Path.segment (1,0) (1,1)))) = 0 :=
  volume_range_eq_zero_of_isPiecewiseC1
    ((Path.isPiecewiseC1_segment _ _).trans (Path.isPiecewiseC1_segment _ _))

-- A stationary path is enough to cover the boundary of a singleton.
example : volume (frontier ({(0,0)} : Set (ℝ × ℝ))) = 0 := by
  let γ := Path.segment ((0,0) : ℝ × ℝ) (0,0)
  apply volume_frontier_eq_zero_of_path_cover (ι := Unit) (fun _ => γ)
    (fun _ => Path.isPiecewiseC1_segment _ _)
  intro x hx
  have := isClosed_singleton.frontier_subset hx
  obtain rfl := mem_singleton_iff.mp this
  exact mem_iUnion.mpr ⟨(), γ.source_mem_range⟩
