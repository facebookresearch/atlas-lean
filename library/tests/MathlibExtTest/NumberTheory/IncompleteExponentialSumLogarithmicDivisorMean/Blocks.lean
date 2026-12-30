/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Blocks

open MetaMathlibExt.LogarithmicDivisorMean Real Finset

-- Both terms at the lower endpoint are at jumps of the fractional part.
example : 2 + 2.35 ≤ 2.1 * log 4 * exp (log 4 / 3) := by
  have h := sawtooth_budget (x := 4) le_rfl
  have hs : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have he : (∑ i ∈ Icc 1 ⌊√(4 : ℝ)⌋₊, (Int.fract (4 / i : ℝ) - 1 / 2)) = -1 := by
    rw [hs, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    rw [sum_insert (by decide), sum_singleton, Nat.cast_one, div_one, Nat.cast_ofNat,
      show (4 : ℝ) / 2 = 2 by norm_num, Int.fract_ofNat, Int.fract_ofNat]
    norm_num
  rw [he, abs_neg, abs_one, mul_one] at h
  exact h
