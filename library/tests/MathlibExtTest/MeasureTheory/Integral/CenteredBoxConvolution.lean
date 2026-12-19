/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.CenteredBoxConvolution

open Set MeasureTheory Convolution

local notation "box" => (fun (r c : ℝ) ↦ Set.indicator (Set.Icc (-r) r) (fun _ ↦ c))

-- For equal widths the central plateau collapses to the vertex of a tent.
example : (box 1 1 ⋆ box 1 (1 / 2)) (3 / 2) = 1 / 4 := by
  convert (Real.convolution_centered_box 1 (3 / 2) (by norm_num)).2 using 1 <;> norm_num

-- A wide window still has unit integral, but at the center it averages to only one half.
example : (∫ y, box 2 (1 / 4) y) = 1 ∧ (box 1 1 ⋆ box 2 (1 / 4)) 0 = 1 / 2 := by
  have h := Real.convolution_centered_box 2 0 (by norm_num)
  norm_num at h ⊢
  exact h

-- The left touching point is not in the strict positivity set.
example : ¬0 < (box 1 1 ⋆ box 2 (1 / (2 * 2))) (-3) := by
  rw [Real.convolution_centered_box_pos_iff 2 (-3) (by norm_num)]
  norm_num

-- Just inside that endpoint the value is positive.
example : 0 < (box 1 1 ⋆ box 2 (1 / (2 * 2))) (-5 / 2) :=
  (Real.convolution_centered_box_pos_iff 2 (-5 / 2) (by norm_num)).mpr (by norm_num)

-- For a narrow box, the boundary of the plateau is included.
example : (box 1 1 ⋆ box (1 / 2) (1 / (2 * (1 / 2)))) (1 / 2) = 1 := by
  have h := (Real.convolution_centered_box_plateau_iff (1 / 2) (1 / 2) (by norm_num)).2.mpr
    (by norm_num)
  norm_num at h ⊢
  exact h

-- Conversely, when the radii agree, reaching the peak forces x to be zero.
example (x : ℝ) (hx : (box 1 1 ⋆ box 1 (1 / (2 * 1))) x = 1) : x = 0 := by
  have h := (Real.convolution_centered_box_plateau_iff 1 x (by norm_num)).2.mp (by simpa using hx)
  simpa using h
