/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PriceIntervals
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Applying the first interval to a power of two -/

namespace MetaMathlibExt.Robin

example {z d : ℕ} (h : HighPrice z d) (hl : endpointTest z d 850) (hu : endpointTest z d 1000) :
    (ArithmeticFunction.sigma 1 8192 : ℝ) <
      Real.exp Real.eulerMascheroniConstant * (8192 : ℕ) * Real.log (Real.log (8192 : ℕ)) := by
  refine robin_of_endpoints (by decide) ⟨h, hl, hu⟩ (by decide) ?_ ?_ <;>
    rw [show ((8192 : ℕ) : ℝ) = 2 ^ 13 by norm_num, Real.log_pow] <;>
    push_cast <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end MetaMathlibExt.Robin
