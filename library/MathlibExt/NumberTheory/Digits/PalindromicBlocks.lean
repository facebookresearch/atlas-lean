/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Palindrome
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasures
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Palindrome reciprocal sums by digit length

`Nat.digits` lists the least significant digit first. Reversing this convention does not
change whether a list is a palindrome.
-/

@[expose] public section

open Finset MetaMathlibExt

namespace PalindromicBlocks

/-- A positive integer whose canonical base-`b` digits form a palindrome. As in
`MetaMathlibExt.palindromeAPCount`, zero is excluded despite its empty digit list. -/
abbrev positive (b n : ℕ) : Prop := 0 < n ∧ (Nat.digits b n).Palindrome

/-- For `b ≥ 2` and `d ≥ 1`, the positive palindromes of exactly `d` digits in base `b`.
The block filters the half-open interval `[b^(d-1), b^d)` by the palindrome test. -/
def block (b d : ℕ) : Finset ℕ :=
  (Ico (b ^ (d - 1)) (b ^ d)).filter (positive b)

/-- **Reciprocal sum of a palindrome block.** For integers `b ≥ 2` and `d ≥ 1`, sum `1 / n`
in the reals over the positive integers in `[b^(d-1), b^d)` whose base-`b` digits without
leading zeros read the same in both directions. This includes every positive single digit
when `d = 1` and never includes zero.

Source: [P. Phunphayap and P. Pongsriiam, *Reciprocal Sum of Palindromes* (Journal of Integer
Sequences 22, 2019, Article 19.8.6, §1, p. 1)][phunphayap2019reciprocal] (not read; unverified). -/
noncomputable def reciprocal (b d : ℕ) : ℝ := ∑ n ∈ block b d, 1 / (n : ℝ)

/-- For `b ≥ 2` and `d ≥ 1`, `positive b n` means exactly that `n` is positive and its digits
are unchanged by reversal. It excludes zero and includes every positive single digit.
The block consists of these palindromes in `[b^(d-1), b^d)`, equivalently those with
`MetaMathlibExt.integerLength b n = d`. Its real reciprocal sum has only positive summands.

The digit tests use `List.Palindrome.iff_reverse_eq`, `Nat.digits_of_lt` and
`List.Palindrome.singleton`. The length criterion combines `Finset.mem_filter`,
`Finset.mem_Ico`, `Nat.lt_digits_length_iff` and `Nat.digits_length_le_iff`. Positivity
uses `one_div_pos` and `Nat.cast_pos`. -/
lemma rules (b d : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d) :
    (∀ n, positive b n ↔ 0 < n ∧ (Nat.digits b n).reverse = Nat.digits b n) ∧
    ¬ positive b 0 ∧ (∀ n, 1 ≤ n → n < b → positive b n) ∧
    (∀ n, n ∈ block b d ↔ positive b n ∧ b ^ (d - 1) ≤ n ∧ n < b ^ d) ∧
    (∀ n, n ∈ block b d ↔ positive b n ∧ integerLength b n = d) ∧
    (∀ n ∈ block b d, (0 : ℝ) < 1 / (n : ℝ)) ∧
    reciprocal b d = ∑ n ∈ block b d, 1 / (n : ℝ) := by
  have mem (n) : n ∈ block b d ↔ positive b n ∧ b ^ (d - 1) ≤ n ∧ n < b ^ d := by
    rw [block, mem_filter, mem_Ico, and_comm]
  refine ⟨fun _ => and_congr_right' List.Palindrome.iff_reverse_eq,
    by simp [positive], ?_, mem, ?_, ?_, rfl⟩
  · intro n hn hl
    refine ⟨hn, ?_⟩
    rw [Nat.digits_of_lt b n (Nat.one_le_iff_ne_zero.mp hn) hl]
    exact List.Palindrome.singleton n
  · intro n
    rw [mem, ← Nat.lt_digits_length_iff hb, ← Nat.digits_length_le_iff hb, integerLength]
    exact and_congr_right' (by omega)
  · intro n hn
    exact one_div_pos.mpr (Nat.cast_pos.mpr ((mem n).mp hn).1.1)

end PalindromicBlocks
