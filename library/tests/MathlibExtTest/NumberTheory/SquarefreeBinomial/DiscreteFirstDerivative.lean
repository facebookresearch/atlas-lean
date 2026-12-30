/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.DiscreteFirstDerivative
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.SquarefreeBinomial

open scoped FourierTransform

example (n : ℕ) :
    ‖∑ i ∈ Finset.range n, (𝐞 (-(i : ℝ) / 4) : ℂ)‖ ≤ 1 / (1 / 4) := by
  rw [← Nat.Ico_zero_eq_range]
  apply first_difference_bound (Nat.zero_le n) (fun i => -(i : ℝ) / 4) (by norm_num)
  · intro i _
    push_cast
    constructor <;> linarith
  · intro i _
    push_cast
    linarith
