/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import MathlibExt.MeasureTheory.Measure.Hausdorff.Circle

/-!
# Tests for the length of a circle

These examples compute the length of the unit circle and of a half circle in `ℂ`, of a circle in
the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, and of a circle drawn in the first two coordinates
of `EuclideanSpace ℝ (Fin 3)`.
-/

@[expose] public section

open Metric Set Real
open scoped MeasureTheory

namespace MathlibExtTest.MeasureTheory.Measure.Hausdorff.Circle

-- The unit circle in `ℂ` has length `2π`.
example : μH[1] (sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * π) := by
  simp [Complex.hausdorffMeasure_sphere]

-- An upper half circle of radius `3` has length `3π`.
example (c : ℂ) : μH[1] (circleMap c 3 '' Icc 0 π) = ENNReal.ofReal (3 * π) := by
  rw [Complex.hausdorffMeasure_image_circleMap_Icc c 3 pi_pos.le (by linarith [pi_pos])]
  norm_num

-- A circle of radius `R` in the Euclidean plane has length `2πR`.
example (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    μH[1] (sphere c R) = ENNReal.ofReal (2 * π * R) :=
  MeasureTheory.hausdorffMeasure_sphere_of_finrank_eq_two (by simp) c R

-- A circle in a plane of a three-dimensional space, as the image of a circle of `ℂ` under the
-- isometry `z ↦ (re z, im z, 0)`.
example (R : ℝ) :
    μH[1] ((fun z : ℂ ↦ !₂[z.re, z.im, 0]) '' sphere 0 R) = ENNReal.ofReal (2 * π * R) := by
  refine Isometry.hausdorffMeasure_image_sphere_complex (Isometry.of_dist_eq fun z w ↦ ?_) 0 R
  rw [EuclideanSpace.dist_eq, Complex.dist_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

end MathlibExtTest.MeasureTheory.Measure.Hausdorff.Circle
