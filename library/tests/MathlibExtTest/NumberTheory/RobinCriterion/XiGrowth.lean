/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.XiGrowth

/-! # Nonvanishing and the growth bound along the imaginary axis -/

namespace MetaMathlibExt.Robin

example : RiemannXi.riemannXi (1 / 2) ≠ 0 := by
  simpa [centeredXi] using centeredXi_zero_ne

example : ∀ᶠ t : ℝ in Filter.atTop,
    ‖centeredXi (t * Complex.I)‖ ≤ Real.exp (4 * t * Real.log t) * ‖centeredXi 0‖ := by
  filter_upwards [centeredXi_growth, Filter.eventually_ge_atTop 0] with t ht h0
  exact ht _ (by rw [norm_mul, Complex.norm_of_nonneg h0, Complex.norm_I, mul_one])

end MetaMathlibExt.Robin
