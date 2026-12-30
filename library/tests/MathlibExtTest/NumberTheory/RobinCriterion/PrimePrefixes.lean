/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PrimePrefixes

/-! # Empty, length-one, and length-two prefixes at the smallest prime -/

namespace MetaMathlibExt.Robin

example : primePrefix 2 0 = primeGain 2 0 := by simp [primePrefix, primeGain]

example : primeGain 2 2 ≤ 5 / 8 := by
  have h := (primePrefix_gap (p := 2) le_rfl 2).1
  norm_num [primePrefix, Finset.sum_range_succ] at h
  linarith

example : -Real.log (1 - (2 : ℝ)⁻¹) - primePrefix 2 1 ≤ 1 / 4 := by
  have h := primePrefix_tail (p := 2) (a := 1) le_rfl le_rfl
  norm_num at h ⊢
  exact h

end MetaMathlibExt.Robin
