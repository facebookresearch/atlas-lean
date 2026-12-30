/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Truncation

/-! # First-order truncation and a fourth moment -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments
open scoped BigOperators

example (z : ℂ) : truncExp 2 z = 1 + z := by
  simp [truncExp, Finset.sum_range_succ]

example {P : Finset ℕ} {F : ℝ → ℂ} {G : (P → Fin 4) → ℂ}
    (h : Majorizes 1 F G) :
    (𝔼 w, ‖G w‖ ^ 4) ≤ 4 * 𝔼 w, Real.exp (2 * (G w).re) := by
  have hp := h.expect_pow_le 2 (z := 1) zero_lt_one
  norm_num [Nat.factorial] at hp
  exact hp

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
