/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.TriangleAreaAfterProjectiveNormalization

/-!
# Triangle area after projective normalization checks

Concrete consumers of
`WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted.triangleAreaAfterProjectiveNormalization`:
the area formula and the lower bound on two non-degenerate triangles, one with unit
weights and one with weights `1, 2, 3`.

## i. Overview

These are elaboration and non-vacuity checks, not new results. Both triangles are
non-degenerate right triangles (areas `2` and `3`); the weights and the lower-bound
parameters are chosen so that every hypothesis is used.

## ii. Key results

No new definitions or results are introduced here, apart from the examples below.

## iii. References

- `MathlibExt.Geometry.TriangleAreaAfterProjectiveNormalization`
-/

namespace MathlibExtTest.Geometry.TriangleAreaAfterProjectiveNormalization

open EuclideanGeometry
open scoped EuclideanGeometry EuclideanSpace

/-- The area formula on the right triangle `(0,0), (2,0), (0,2)` with unit weights:
the unsigned area is `2`. -/
example : |orientedTriangleArea ((WithLp.toLp 2 ![(0 : ℝ) / 1, 0 / 1]) : ℝ²)
    ((WithLp.toLp 2 ![(2 : ℝ) / 1, 0 / 1]) : ℝ²)
    ((WithLp.toLp 2 ![(0 : ℝ) / 1, 2 / 1]) : ℝ²)| = 2 := by
  have heq := (WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted.triangleAreaAfterProjectiveNormalization
    (0 : ℝ) 0 1 2 0 1 0 2 1 zero_lt_one zero_lt_one zero_lt_one).1
  rw [heq]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The area formula with weights `1, 2, 3` on the right triangle `(0,0), (2,0), (0,3)`:
the unsigned area is `3`. -/
example : |orientedTriangleArea ((WithLp.toLp 2 ![(0 : ℝ) / 1, 0 / 1]) : ℝ²)
    ((WithLp.toLp 2 ![(4 : ℝ) / 2, 0 / 2]) : ℝ²)
    ((WithLp.toLp 2 ![(0 : ℝ) / 3, 9 / 3]) : ℝ²)| = 3 := by
  have heq := (WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted.triangleAreaAfterProjectiveNormalization
    (0 : ℝ) 0 1 4 0 2 0 9 3 zero_lt_one (by positivity) (by positivity)).1
  rw [heq]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The lower bound on the unit-weight triangle with `K = 1` and `τ = 4`. -/
example : (4 : ℝ) / (2 * 1 ^ 3) ≤ |orientedTriangleArea
    ((WithLp.toLp 2 ![(0 : ℝ) / 1, 0 / 1]) : ℝ²)
    ((WithLp.toLp 2 ![(2 : ℝ) / 1, 0 / 1]) : ℝ²)
    ((WithLp.toLp 2 ![(0 : ℝ) / 1, 2 / 1]) : ℝ²)| := by
  have hle := (WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted.triangleAreaAfterProjectiveNormalization
    (0 : ℝ) 0 1 2 0 1 0 2 1 zero_lt_one zero_lt_one zero_lt_one).2
  refine hle 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The lower bound with weights `1, 2, 3`, `K = 3` and `τ = 36` gives area at least `2/3`. -/
example : (2 : ℝ) / 3 ≤ |orientedTriangleArea
    ((WithLp.toLp 2 ![(0 : ℝ) / 1, 0 / 1]) : ℝ²)
    ((WithLp.toLp 2 ![(4 : ℝ) / 2, 0 / 2]) : ℝ²)
    ((WithLp.toLp 2 ![(0 : ℝ) / 3, 9 / 3]) : ℝ²)| := by
  have hle := (WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted.triangleAreaAfterProjectiveNormalization
    (0 : ℝ) 0 1 4 0 2 0 9 3 zero_lt_one (by positivity) (by positivity)).2
  have h := hle 3 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num)
  simpa [show (36 : ℝ) / (2 * 3 ^ 3) = 2 / 3 by norm_num] using h

end MathlibExtTest.Geometry.TriangleAreaAfterProjectiveNormalization
