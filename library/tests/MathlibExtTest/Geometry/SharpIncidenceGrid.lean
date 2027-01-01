/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SharpIncidenceGrid

namespace MathlibExt.Geometry.SharpIncidenceGrid

open SzemerediTrotter.IncidenceAlgebra (Plane)
open Finset

example : (points 1).card = 2 ∧ (lines 1).card = 1 ∧
    (pointLineIncidences (points 1) (lines 1)).card = 1 := by
  obtain ⟨hp, hl, hi, _⟩ := card_points_lines_incidences 1 (by decide)
  exact ⟨hp, hl, hi⟩

example : (pointLineIncidences (points 2) (lines 2)).card = 16 :=
  (card_points_lines_incidences 2 (by decide)).2.2.1

-- Taking the largest slope, intercept and abscissa reaches the top-right corner.
example : ((!₂[2, 8] : Plane), slopeInterceptLine 2 4) ∈
    pointLineIncidences (points 2) (lines 2) := by
  classical
  rw [pointLineIncidences, mem_filter, mem_product, points, lines, mem_image, mem_image]
  refine ⟨⟨⟨(2, 8), by decide, ?_⟩, ⟨(2, 4), by decide, ?_⟩⟩, ?_⟩
  · norm_num
  · norm_num
  · rw [mem_slopeInterceptLine]
    norm_num

example : ((!₂[2, 8] : Plane), slopeInterceptLine 1 4) ∉
    pointLineIncidences (points 2) (lines 2) := by
  classical
  intro h
  have he := mem_slopeInterceptLine.mp (mem_filter.mp h).2
  norm_num at he

end MathlibExt.Geometry.SharpIncidenceGrid
