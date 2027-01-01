/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.ZhangZagier.Flammang
import MathlibExt.NumberTheory.Height.ZhangZagierBoundsDoche2001LeZhangZagierEssentialMinimum

open MathlibExt.NumberTheory.Height
open MathlibExt.NumberTheory.Height.ZhangZagier.Flammang

-- Code 100 doubles the slope. The last base-100 digit changes the fractional part.
example : slope 100 = 2 * slope 0 ∧ slope 1 * 128 = 129 * slope 0 := by decide +kernel
example : bias 100 = 1693147180 ∧ bias 1 = 1007782140 := by decide +kernel

-- The two charts meet at one. The outer chart includes t = 4 via the reciprocal 1/4.
example : Covers inside 0 524288 ∧ Covers outside 131072 524288 :=
  ⟨inner_cover, outer_cover⟩

-- A threshold beyond the earlier lower bound, with the non-strict sublevel condition unfolded.
example : {α : AlgebraicClosure ℚ | IsIntegral ℤ α ∧
    NumberField.absLogHeight₁ α + NumberField.absLogHeight₁ (1 - α) ≤ 0.248739}.Finite := by
  apply (flammang2018_le_zhangZagierEssentialMinimum 0.248739 (by norm_num)).subset
  exact fun _ h => ⟨h.2, h.1⟩
