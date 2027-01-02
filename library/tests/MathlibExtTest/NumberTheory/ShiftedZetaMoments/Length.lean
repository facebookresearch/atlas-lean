/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Length

/-! # The first dyadic scale and one exceptional factor -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (L : ℝ) : 16 * (2 * level 1 L 1) = L / 32 := by
  simpa [blockSize] using power_length (b := 1) one_pos L 1

example (j : ℕ) :
    (j + 1 : ℝ) * Real.exp (-2 * ((2 : ℝ) ^ j) ^ 4) ≤ Real.exp (-j) := by
  simpa [blockSize] using witness_decay (b := 1) one_pos j

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
