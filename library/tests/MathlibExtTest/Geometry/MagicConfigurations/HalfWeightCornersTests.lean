/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.MagicConfigurations.HalfWeightCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the three half-weight corners step

The hypotheses force `w₁ = w₃` and `w₂ = w₄`, so every instance satisfying them has the shape
`a, b, a, b` with `a + b = 1/2`, and then all four consecutive sums are one half. No instance
can therefore separate the conclusion from the hypotheses: the test below is an instantiation,
and that is the coverage this lemma admits.
-/

open MathlibExt.Geometry.MagicConfigurations

namespace MathlibExtTest.Geometry.MagicConfigurations.HalfWeightCornersTests

/-- The lemma at the weights `1/8, 3/8, 1/8, 3/8`. -/
private example : (3 / 8 : ℝ) + 1 / 8 = 1 / 2 :=
  add_eq_half_of_three_half_corners (w₁ := 1 / 8) (w₂ := 3 / 8) (w₃ := 1 / 8) (w₄ := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The shape the hypotheses force: the opposite weights are equal. -/
private example {w₁ w₂ w₃ w₄ : ℝ} (h₁₂ : w₁ + w₂ = 1 / 2) (h₂₃ : w₂ + w₃ = 1 / 2)
    (h₃₄ : w₃ + w₄ = 1 / 2) : w₁ = w₃ ∧ w₂ = w₄ :=
  ⟨by linarith, by linarith⟩

end MathlibExtTest.Geometry.MagicConfigurations.HalfWeightCornersTests
