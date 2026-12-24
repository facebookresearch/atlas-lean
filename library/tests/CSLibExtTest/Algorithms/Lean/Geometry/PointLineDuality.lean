/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.PointLineDuality

/-! # Tests for point–line duality -/

namespace Cslib.Algorithms.Lean.Geometry.PointLineDualityTest

open NonverticalLine PointLineDuality

private theorem signed_height :
    verticalResidual (2, 5) (graph 3 (-2)) = 1 ∧
    verticalResidual (3, 2) (pointLineDuality (2, 5)) = 1 := by
  constructor
  · norm_num
  · have h := verticalResidual_duality (2, 5) (graph 3 (-2))
    norm_num at h
    linarith only [h]

-- `(2,4)` lies on the primal line. With the wrong intercept sign the dual point misses its line.
private theorem incidence_sign :
    ((2, 4) : ℝ × ℝ) ∈ (graph 3 (-2)).val.val ∧
    ((3, 2) : ℝ × ℝ) ∈ (pointLineDuality (2, 4)).val.val ∧
    ((3, -2) : ℝ × ℝ) ∉ (pointLineDuality (2, 4)).val.val := by
  norm_num

-- A nonvertical line cannot join distinct points of the vertical line `x = 1`.
private theorem no_same_x_join : ¬ ∃ L : NonverticalLine,
    ((1, 0) : ℝ × ℝ) ∈ L.val.val ∧ ((1, 1) : ℝ × ℝ) ∈ L.val.val := by
  rintro ⟨L, h₀, h₁⟩
  obtain ⟨p, rfl⟩ := pointLineDuality.surjective L
  have a := (mem_dual ..).1 h₀
  have b := (mem_dual ..).1 h₁
  norm_num at a b
  linarith only [a, b]

-- The excluded vertical affine span is not the underlying space of any nonvertical line.
private theorem vertical_excluded (L : NonverticalLine) :
    L.val.val ≠ line[ℝ, ((1, 0) : ℝ × ℝ), (1, 1)] := by
  intro h
  apply no_same_x_join
  refine ⟨L, ?_⟩
  rw [h]
  exact ⟨left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩

-- Distinct parallel lines do not meet.
private theorem parallel_disjoint :
    (graph 2 1).val.val.Parallel (graph 2 3).val.val ∧
      ¬ ∃ p : ℝ × ℝ, p ∈ (graph 2 1).val.val ∧ p ∈ (graph 2 3).val.val := by
  constructor
  · simp [parallel_iff]
  · rintro ⟨p, hp, hq⟩
    rw [mem_graph] at hp hq
    linarith only [hp, hq]

-- The origin is dual to the horizontal axis. A line paired with itself has more than one
-- common point: uniqueness cannot be obtained by simply dropping nonparallelism.
private theorem coincident_axis :
    ¬ ∃! p : ℝ × ℝ, p ∈ (pointLineDuality (0, 0)).val.val ∧ p ∈ (graph 0 0).val.val := by
  intro h
  have he : ((0, 0) : ℝ × ℝ) = (1, 0) := h.unique (by norm_num) (by norm_num)
  norm_num at he

-- `y = 3x-2` and `y = x+2` cross at `(2,4)`; their dual points are `(3,2)` and `(1,-2)`.
private theorem crossing_join :
    (pointLineDuality (2, 4)).val.val = line[ℝ, ((3, 2) : ℝ × ℝ), (1, -2)] := by
  have hn : ¬ (graph 3 (-2)).val.val.Parallel (graph 1 2).val.val := by norm_num [parallel_iff]
  have h := (intersection_iff_dual_eq_span _ _ hn (2, 4)).mp (by norm_num)
  simpa using h

-- `(1,4)` lies above `y = 2x+1`; its dual line `y = x-4` passes below the dual point `(2,-1)`.
private theorem above_reverses :
    ∃ q ∈ (pointLineDuality (1, 4)).val.val, q.1 = 2 ∧ q.2 < -1 := by
  have h := ((reversesOrder_and_preservesIncidence.1 (1, 4) (graph 2 1)).1).mp
    ⟨(1, 3), by norm_num, rfl, by norm_num⟩
  simpa using h

-- `y = 3x-2` and `y = x+2` meet only at `(2,4)`, whose dual line passes through `(3,2)` and
-- `(1,-2)`.
private theorem unique_crossing (q : ℝ × ℝ) :
    q ∈ (graph 3 (-2)).val.val ∧ q ∈ (graph 1 2).val.val ↔ q = (2, 4) :=
  ((reversesOrder_and_preservesIncidence.2.1 3 (-2) 1 2 (by norm_num) (2, 4)).mpr
    (by norm_num)) q

-- Two distinct points of the vertical line `x = 1`, the first repeated: no nonvertical line
-- contains them, and their dual lines, which are parallel, share no point.
private theorem vertical_pair_no_common_point : ¬ ∃ q : ℝ × ℝ,
    q ∈ (pointLineDuality (1, 0)).val.val ∧ q ∈ (pointLineDuality (1, 0)).val.val ∧
      q ∈ (pointLineDuality (1, 1)).val.val := by
  rw [← reversesOrder_and_preservesIncidence.2.2]
  rintro ⟨L, h₀, -, h₁⟩
  exact no_same_x_join ⟨L, h₀, h₁⟩

end Cslib.Algorithms.Lean.Geometry.PointLineDualityTest
