/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.DyadicBlocks

open Finset MetaMathlibExt Real
open Complex (I)

example : ∃ C : ℝ, ∀ U : ℝ, 1 ≤ U → ∀ M : ℕ, 1 ≤ M → M ≤ 4 * U →
    (∫ t in U / 2..U, ‖∑ n ∈ Ico M (2 * M),
      LSeries.term (fun m => (-1 : ℂ) ^ m) (11 / 14 + t * I) n‖ ^ 16) ≤
        C * U * (1 + log U) ^ 71 ∧
    (∫ t in U / 2..U, ‖∑ n ∈ Ico M (2 * M),
      LSeries.term (fun m => (-1 : ℂ) ^ m) (25 / 28 + t * I) n‖ ^ 32) ≤
        C * U * (1 + log U) ^ 71 := by
  obtain ⟨C, _, h⟩ := integral_alternating_block_le
  refine ⟨C, fun U hu M hm hx => ?_⟩
  constructor
  · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      h hu hm hx (by norm_num : (0 : ℝ) ≤ 11 / 14) (by decide : 16 ≤ 16) (by norm_num)
  · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      h hu hm hx (by norm_num : (0 : ℝ) ≤ 25 / 28) (by decide : 16 ≤ 32) (by norm_num)
