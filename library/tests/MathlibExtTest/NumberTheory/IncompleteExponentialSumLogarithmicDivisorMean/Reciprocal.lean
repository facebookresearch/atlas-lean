/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Reciprocal

open MetaMathlibExt.LogarithmicDivisorMean Real Finset

private lemma half_floor : ⌊(50.5 : ℝ)⌋₊ = 50 := Nat.floor_eq_iff (by norm_num) |>.mpr
  ⟨by norm_num, by norm_num⟩

-- At a half-integral endpoint the block can contain more than M integers.
example : (Ioc ⌊(50.5 : ℝ)⌋₊ ⌊2 * (50.5 : ℝ)⌋₊).card = 51 := by
  rw [Nat.card_Ioc, half_floor]
  norm_num

example {a : ℝ} (ha : 0 < a) :
    ‖∑ i ∈ Ioc 50 101, Complex.exp (2 * (π : ℂ) * Complex.I * ((a / (i : ℕ) : ℝ) : ℂ))‖ ≤
      3.75 * √(a / 50.5) + 10 * √(50.5 ^ 3 / a) := by
  have h := norm_reciprocal_block ha (by norm_num : (50 : ℝ) ≤ 50.5)
  rw [half_floor, show ⌊2 * (50.5 : ℝ)⌋₊ = 101 by norm_num] at h
  exact h
