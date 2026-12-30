/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.IntermediateLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Powers of two with exponents from 650 through 1000 under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) {k : ℕ} (hl : 650 ≤ k) (hu : k ≤ 1000) :
    (ArithmeticFunction.sigma 1 (2 ^ k) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * ((2 ^ k : ℕ) : ℝ) *
        Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) := by
  have hl' : 650 ≤ (k : ℝ) := by exact_mod_cast hl
  have hu' : (k : ℝ) ≤ 1000 := by exact_mod_cast hu
  refine robin_of_intermediate_log rh (by positivity) ?_ ?_ <;> push_cast <;>
    rw [Real.log_pow] <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end MetaMathlibExt.Robin
