/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PeanoSurface

open PeanoSurface

-- The two parabolas of zeros bound a strip of positive height.
example : height (1, 1) = 0 ∧ height (2, 1) = 0 ∧ height (3/2, 1) = 1/4 := by
  norm_num [height]

-- Even in an oblique direction the linear part at the origin vanishes.
example : fderiv ℝ height 0 ((3, -4) : ℝ × ℝ) = 0 := by rw [hasFDerivAt_height_zero.fderiv]; rfl

-- Both the exceptional vertical direction and an oblique direction have a local maximum.
example : IsLocalMax (fun t : ℝ => height (0, t)) 0 ∧
    IsLocalMax (fun t : ℝ => height (t, 2 * t)) 0 := by
  exact ⟨by simpa using isLocalMax_on_each_line 0 1,
    by simpa [mul_comm] using isLocalMax_on_each_line 1 2⟩

-- A nonzero point arbitrarily near the origin on the witness parabola has positive height.
example (t : ℝ) (ht : t ≠ 0) : height (3 / 2 * t ^ 2, t) > height (0, 0) := by
  rw [not_isLocalMax_height_zero.2 t, show height (0, 0) = 0 by norm_num [height]]
  positivity

example (h : IsLocalMax height (0, 0)) : False := not_isLocalMax_height_zero.1 h
