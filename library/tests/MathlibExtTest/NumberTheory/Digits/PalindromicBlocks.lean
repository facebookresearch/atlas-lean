/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.PalindromicBlocks
import MathlibExt.NumberTheory.PalindromesArithmeticProgressions
import Mathlib.Tactic.NormNum

/-! # Tests for palindromes grouped by digit length -/

open Finset MetaMathlibExt PalindromicBlocks

/-- Zero has a palindromic digit list but is not a positive palindrome. -/
example (b : ℕ) (hb : 2 ≤ b) : (Nat.digits b 0).Palindrome ∧ ¬ positive b 0 := by
  rw [Nat.digits_zero]
  exact ⟨List.Palindrome.nil, (rules b 1 hb le_rfl).2.1⟩

/-- The one-digit block counts the same positive integers as the progression modulo one. -/
example (b : ℕ) (hb : 2 ≤ b) : (block b 1).card = palindromeAPCount b (b - 1) 1 0 := by
  obtain ⟨_, _, single, mem, _⟩ := rules b 1 hb le_rfl
  rw [palindromeAPCount]
  congr 1
  ext n
  rw [mem, mem_filter, mem_Icc, Nat.sub_self, pow_zero, pow_one]
  constructor
  · rintro ⟨hp, hn, hl⟩
    exact ⟨⟨hn, Nat.le_sub_one_of_lt hl⟩, hp.2, Nat.modEq_one⟩
  · rintro ⟨⟨hn, hl⟩, _, _⟩
    have hu : n < b := by omega
    exact ⟨single n hn hu, hn, hu⟩

/-- The first ternary block includes one and two, but not the upper endpoint three. -/
example : block 3 1 = {1, 2} := by decide

/-- The three-digit binary palindromes are `101` and `111`. -/
example : block 2 3 = {5, 7} ∧ reciprocal 2 3 = 12 / 35 := by
  have h : block 2 3 = {5, 7} := by decide
  exact ⟨h, by norm_num [reciprocal, h]⟩
