/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PrimeDeficit

/-! # Uniform saving for the first prime above the lower endpoint at 450 -/

namespace MetaMathlibExt.Robin

example (a : ℕ) : 0.48 * (31 : ℝ)⁻¹ ^ 2 ≤ primeDeficit 450 31 a := by
  apply primeDeficit_lower le_rfl _ _ a
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  · norm_num

end MetaMathlibExt.Robin
