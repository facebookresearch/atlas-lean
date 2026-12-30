/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.LargeLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Powers of two with exponent at least one million under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) {k : ℕ} (hk : 1000000 ≤ k) :
    (ArithmeticFunction.sigma 1 (2 ^ k) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * ((2 ^ k : ℕ) : ℝ) *
        Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) := by
  refine robin_of_large_log rh (by positivity) ?_
  push_cast
  rw [Real.log_pow]
  have : 1000000 ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [Real.log_two_gt_d9]

end MetaMathlibExt.Robin
