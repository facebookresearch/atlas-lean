/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CoarserCompleteness.Characters
import Mathlib.Analysis.Normed.Group.AddCircle

/-! The point to separate can itself have order two. -/

example : ∃ χ : AddCircle (1 : ℝ) →ₜ+ AddCircle (1 : ℝ),
    χ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  apply CoarserCompleteness.compact_character
  intro h
  have hn := AddCircle.norm_half_period_eq (1 : ℝ)
  rw [h, norm_zero] at hn
  norm_num at hn
