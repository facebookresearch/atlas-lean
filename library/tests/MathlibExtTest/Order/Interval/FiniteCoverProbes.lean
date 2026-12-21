/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Interval.FiniteCoverProbes
import Mathlib.Tactic.NormNum

/-! Closed endpoint hits alone do not establish coverage. -/

namespace FiniteIntervalCover.Tests

example : ¬ Pass 0 1 {0,1/2,1} {(0,1/2),(1,1)} := by
  intro h; have atHalf := h (1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at atHalf
example : Pass 0 1 {0,1/2,1} {(0,1/2),(1/2,1)} := by
  intro x hx _ h; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> norm_num at *

end FiniteIntervalCover.Tests
