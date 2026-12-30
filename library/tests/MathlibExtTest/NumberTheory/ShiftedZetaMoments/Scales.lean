/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Scales

/-! # First two levels and an empty sum -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example : level 1 128 0 = 2 := by norm_num [level, blockSize]

example : level 1 128 1 = 1 / 8 := by norm_num [level, blockSize]

example (b : ℕ) : ∑ j ∈ (∅ : Finset ℕ), (blockSize b j : ℝ)⁻¹ = 0 := by simp

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
