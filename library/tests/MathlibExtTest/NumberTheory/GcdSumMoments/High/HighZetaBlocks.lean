/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.HighZetaBlocks

open MetaMathlibExt Real
open Complex (I)

example : ∃ A : ℝ, 0 < A ∧ ∀ U : ℝ, 1 ≤ U →
    (∫ t in U / 2..U, ‖riemannZeta (11 / 14 + t * I)‖ ^ 16) ≤ A * U * (1 + log U) ^ 87 := by
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
    integral_riemannZeta_high_moment_le (p := 16) le_rfl (b := 11 / 14)
      (by norm_num) (by norm_num) (by norm_num)

example : ∃ A : ℝ, 0 < A ∧ ∀ U : ℝ, 1 ≤ U →
    (∫ t in U / 2..U, ‖riemannZeta (25 / 28 + t * I)‖ ^ 32) ≤ A * U * (1 + log U) ^ 103 := by
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
    integral_riemannZeta_high_moment_le (p := 32) (by decide) (b := 25 / 28)
      (by norm_num) (by norm_num) (by norm_num)
