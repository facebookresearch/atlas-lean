/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SectorialRemainderKernel

/-! # Tests for the pointwise bound for the sectorial remainder kernel -/

open MathlibExt.Analysis.Complex

namespace MathlibExtTest.Analysis.Complex.SectorialRemainderKernel

-- At `z = i` the bound reads `|λ / (λ - i)| ≤ 1`.
example (lam : ℝ) : ‖(lam : ℂ) / (lam - Complex.I)‖ ≤ 1 := by
  simpa using norm_div_sub_le_norm_div_abs_im lam (z := Complex.I) (by simp)

-- At `λ = 0` the left side is `0`.
example {z : ℂ} (hz : z.im ≠ 0) : ‖((0 : ℝ) : ℂ) / ((0 : ℝ) - z)‖ ≤ ‖z‖ / |z.im| :=
  norm_div_sub_le_norm_div_abs_im 0 hz

-- The bound holds in the lower half-plane too: at `z = -i` it reads `|λ / (λ + i)| ≤ 1`.
example (lam : ℝ) : ‖(lam : ℂ) / (lam + Complex.I)‖ ≤ 1 := by
  simpa [sub_neg_eq_add] using norm_div_sub_le_norm_div_abs_im lam (z := -Complex.I) (by simp)

end MathlibExtTest.Analysis.Complex.SectorialRemainderKernel
