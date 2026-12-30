/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Block

/-! # A block consisting of the prime two -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (c : ℕ → ℂ) (t : ℝ) :
    block c {2} t = c 2 * wave 2 t + c 4 * wave 4 t := by
  simp [block]

example (c : ℕ → ℂ) :
    Majorizes (2 * Real.log 2) (block c {2}) (rootBlock (P := {2}) c {2}) := by
  apply majorizes_block _ _ (Real.log_nonneg (by norm_num))
  simp

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
