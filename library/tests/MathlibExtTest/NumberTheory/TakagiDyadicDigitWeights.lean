/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.TakagiDyadicDigitWeights
import MathlibExt.NumberTheory.TakagiDyadicSlope

/-! # Tests for the binary digit-weight formulas for dyadic Takagi values -/

open Finset MetaMathlibExt

private theorem takagi_zero (j : ℤ) : takagiNewdef 0 j = 0 := by
  have hbit (p : ℤ) : takagiBit 0 p = 0 := by simp [takagiBit_eq]
  simp [takagiNewdef_eq, takagiEll_succ, hbit]

-- Evaluate the Takagi value from the three consecutive slopes, and compute both finite sums
-- separately. The binary digits of 11 are 1011, so both nonzero bits and a zero bit are tested.
example :
    takagiNewdef 3 2 =
        (∑ i ∈ range 3, 2 ^ i * ((11 / 2 ^ i % 2 : ℕ) : ℝ) *
          (3 - i - 2 * ∑ j ∈ Icc i 3, ((11 / 2 ^ j % 2 : ℕ) : ℝ) + 4)) / 8 ∧
      takagiNewdef 3 2 =
        (∑ i ∈ range 3, 2 ^ i * ((11 / 2 ^ i % 2 : ℕ) : ℝ) *
          (3 - i - 2 * (Nat.digits 2 (11 / 2 ^ i)).sum + 4)) / 8 := by
  have ht : takagiNewdef 3 2 = 5 / 8 := by
    have h₀ := hammingWeight_eq_takagi_diff 3 0 (by decide)
    have h₁ := hammingWeight_eq_takagi_diff 3 1 (by decide)
    have h₂ := hammingWeight_eq_takagi_diff 3 2 (by decide)
    have h8 : (Nat.digits 2 8).sum = 1 := by decide
    have h9 : (Nat.digits 2 9).sum = 2 := by decide
    have h10 : (Nat.digits 2 10).sum = 2 := by decide
    norm_num [takagi_zero, h8, h9, h10] at h₀ h₁ h₂
    linarith
  have hI₀ : Icc 0 3 = range 4 := by decide
  have hI₁ : Icc 1 3 = {1, 2, 3} := by decide
  have hI₂ : Icc 2 3 = {2, 3} := by decide
  have h11 : (Nat.digits 2 11).sum = 3 := by decide
  have h5 : (Nat.digits 2 5).sum = 2 := by decide
  have h2 : (Nat.digits 2 2).sum = 1 := by decide
  constructor
  · norm_num [ht, sum_range_succ, hI₀, hI₁, hI₂, sum_insert]
  · norm_num [ht, sum_range_succ, h11, h5, h2]

-- With no fractional digits, both weighted sums are empty.
example :
    takagiNewdef 0 (-1) =
        ∑ i ∈ range 0, 2 ^ i * ((1 / 2 ^ i % 2 : ℕ) : ℝ) *
          (0 - i - 2 * ∑ j ∈ Icc i 0, ((1 / 2 ^ j % 2 : ℕ) : ℝ) + 4) ∧
      takagiNewdef 0 (-1) =
        ∑ i ∈ range 0, 2 ^ i * ((1 / 2 ^ i % 2 : ℕ) : ℝ) *
          (0 - i - 2 * (Nat.digits 2 (1 / 2 ^ i)).sum + 4) := by
  simp [takagi_zero]

-- Apply the public API at a different interior dyadic point.
example : takagiNewdef 5 ((3 : ℤ) - 1) =
    (∑ i ∈ range 3, 2 ^ i * (((2 ^ 3 + 5) / 2 ^ i % 2 : ℕ) : ℝ) *
      (3 - i - 2 * (Nat.digits 2 ((2 ^ 3 + 5) / 2 ^ i)).sum + 4)) / 2 ^ (3 : ℕ) :=
  (takagi_dyadic_eq_sum_digit_weight 3 5 (by decide)).2
