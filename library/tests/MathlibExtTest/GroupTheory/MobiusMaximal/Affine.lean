/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Affine

open MobiusMaximal

/-- Translation and dilation together can move the antipode while fixing the pole. -/
example : ∃ f : Circle ≃ₜ Circle, f 1 = 1 ∧ f (-1) = point 3 ∧ f (point 1) = point 5 := by
  obtain ⟨f, h, he, _⟩ := exists_affine (by norm_num : (0 : ℝ) < 2) 3
  refine ⟨f, h, ?_, ?_⟩
  · simpa [point, angle] using he 0
  · rw [he]; norm_num
