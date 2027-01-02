/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.Forward

/-! # The first eligible integer and the full forward implication -/

namespace MetaMathlibExt.Robin

example : (ArithmeticFunction.sigma 1 5041 : ℝ) <
    Real.exp Real.eulerMascheroniConstant * (5041 : ℕ) * Real.log (Real.log (5041 : ℕ)) := by
  apply robin_of_small_log (by decide)
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < (5041 : ℕ))
    (by norm_num : ((5041 : ℕ) : ℝ) ≤ 2 ^ 13)
  rw [Real.log_pow] at h
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  push_cast at h ⊢
  linarith

example (rh : RiemannHypothesis) : ∀ n : ℕ, 5040 < n →
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) :=
  robin_of_rh rh

end MetaMathlibExt.Robin
