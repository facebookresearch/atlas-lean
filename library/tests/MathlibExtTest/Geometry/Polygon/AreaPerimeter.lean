/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polygon.AreaPerimeter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Tests for the closing edge, signed orientation, and homogeneity of polygon measurements. -/

@[expose] public section

open Complex

private def square : Polygon ℂ 4 := ⟨![0, 1, 1 + I, I]⟩
private def clockwise : Polygon ℂ 4 := ⟨![0, I, 1 + I, 1]⟩

example : square.shoelaceArea = 1 := by
  norm_num [Polygon.shoelaceArea, square, Fin.sum_univ_succ, finRotate_apply, Complex.areaForm,
    Complex.mul_im]

example : clockwise.shoelaceArea = -1 := by
  norm_num [Polygon.shoelaceArea, clockwise, Fin.sum_univ_succ, finRotate_apply, Complex.areaForm,
    Complex.mul_im]

example : square.cyclicPerimeter = 4 := by
  norm_num [Polygon.cyclicPerimeter, square, Fin.sum_univ_succ, finRotate_apply, Complex.dist_eq]

example : (⟨fun j => (-2 : ℝ) • square j⟩ : Polygon ℂ 4).shoelaceArea =
    4 * square.shoelaceArea := by
  rw [Polygon.shoelaceArea_smul]
  norm_num

example : (⟨fun j => (-2 : ℝ) • square j⟩ : Polygon ℂ 4).cyclicPerimeter =
    2 * square.cyclicPerimeter := by
  rw [Polygon.cyclicPerimeter_smul]
  norm_num
