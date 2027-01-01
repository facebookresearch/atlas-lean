/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.RealIntervalProductWidth
import Mathlib.Tactic.NormNum

/-! # Tests for the width of a product of real intervals -/

open NonemptyInterval

private abbrev Y : NonemptyInterval ℝ := ⟨(-2, 3), by norm_num⟩
private abbrev U : NonemptyInterval ℝ := ⟨(-4, 5), by norm_num⟩

-- Both intervals contain `0`: the product is `[-12, 15]`, and the bound is `3 * 9 + 5 * 5 = 52`.
example : (Y.realArithmetic U).product.length = 27 := by
  have h := (Y.realArithmetic U).product_endpoints
  rw [length, h]
  norm_num [Y, U, min_def, max_def]

example : (Y.realArithmetic U).product.length ≤ 52 := by
  have h := length_realArithmetic_product_le Y U
  norm_num [length, Y, U, abs_of_pos, abs_of_neg] at h ⊢
  exact h

-- For a point interval `[a, a]` the bound is `|a| * w(Y)`, and for two point intervals it is `0`.
example (a : ℝ) (Z : NonemptyInterval ℝ) :
    ((pure a).realArithmetic Z).product.length ≤ |a| * Z.length := by
  simpa using length_realArithmetic_product_le (pure a) Z

example (a b : ℝ) : ((pure a).realArithmetic (pure b)).product.length = 0 :=
  le_antisymm (by simpa using length_realArithmetic_product_le (pure a) (pure b)) (length_nonneg _)
