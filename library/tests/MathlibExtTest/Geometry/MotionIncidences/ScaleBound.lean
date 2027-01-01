/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.ScaleBound

/-! # Scale choice for the linear power -/

namespace MathlibExt.Geometry.MotionIncidences

example : ∃ r : ℕ, 1600 ≤ (2 : ℝ) ^ r := by
  obtain ⟨r, h, he⟩ := choose_scale (p := 1) (by norm_num)
  rw [Real.rpow_one, Real.rpow_one] at he
  refine ⟨r, le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ r by positivity)⟩
  linarith

end MathlibExt.Geometry.MotionIncidences
