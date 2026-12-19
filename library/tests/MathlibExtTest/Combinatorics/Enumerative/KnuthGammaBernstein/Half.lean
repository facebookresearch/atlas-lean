/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein

/-! # Exact regressions for the half-argument specialization of Adegoke's Bernstein identity -/

open Finset MetaMathlibExt

private noncomputable def halfSumLeft (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k) ((2 * k) / 2) * (gammaBinom k 0)⁻¹

private noncomputable def halfSumRight (n : ℕ) : ℂ :=
  ∑ k ∈ range (n / 2 + 1),
    (n.choose (2 * k) : ℂ) * 2 ^ n / 2 ^ (4 * k) * ((2 * k).choose k : ℂ) *
      (gammaBinom ((2 * k) / 2) k)⁻¹

-- Degree zero at v = 0 has only the constant term on each side.
example : halfSumLeft 0 = 1 ∧ halfSumRight 0 = 1 := by
  have h₀ : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  simp [halfSumLeft, halfSumRight, h₀]

-- Degree two at v = 0 has terms 1, 2, 3/2 on the left and 4, 1/2 on the right.
example : halfSumLeft 2 = 9 / 2 ∧ halfSumRight 2 = 9 / 2 := by
  have h₀ : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  have h₁ : gammaBinom 1 0 = 1 := by simpa using gammaBinom_natCast 1 0
  have h₂ : gammaBinom 2 0 = 1 := by simpa using gammaBinom_natCast 2 0
  have h₁₁ : gammaBinom 1 1 = 1 := by simpa using gammaBinom_natCast 1 1
  have h₂₁ : gammaBinom 2 1 = 2 := by simpa [Nat.choose] using gammaBinom_natCast 2 1
  have h₄₂ : gammaBinom 4 2 = 6 := by simpa [Nat.choose] using gammaBinom_natCast 4 2
  constructor
  · norm_num [halfSumLeft, sum_range_succ, Nat.choose, h₀, h₁, h₂, h₂₁, h₄₂]
  · norm_num [halfSumRight, sum_range_succ, Nat.choose, h₀, h₁₁]

example : halfSumLeft 2 = halfSumRight 2 := by
  simpa only [halfSumLeft, halfSumRight, Complex.ofReal_zero, add_zero, zero_div] using
    sum_choose_two_pow_gammaBinom 2 0 (by norm_num)
