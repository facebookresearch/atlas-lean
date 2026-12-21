/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.DelimitedCode

/-!
# Tests for delimited codes

The body encodings are the decimal numeral `Nat.toDigits 10` and the unary word
`List.replicate n 'a'`; the delimiter map `delim` sends `true` to `'^'` and `false` to `'-'`.
The last test shows that the encoding is not injective when the delimiter letter is a digit:
`1` followed by `1`, twice, and `111` followed by `1` are both `1111`.
-/

@[expose] public section

namespace MathlibExtTest.InformationTheory.DelimitedCode

open MathlibExt.InformationTheory

/-- The delimiter map of the tests: `'^'` for `true` and `'-'` for `false`. -/
def delim (b : Bool) : Char :=
  if b then '^' else '-'

/-- The delimiter map of the tests is injective. -/
theorem delim_injective : Function.Injective delim := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- No delimiter letter of the tests is a decimal digit. -/
theorem delim_isDigit (b : Bool) : (delim b).isDigit = false := by
  cases b <;> decide

/-! ### `delimitedWord` -/

/-- The codeword of `(12, true)` is the numeral `12` followed by `^`. -/
example : delimitedWord (Nat.toDigits 10) delim (12, true) = ['1', '2', '^'] := by
  simp [delimitedWord, delim, Nat.toDigits_eq_ite]

/-- The delimiter letter comes after the body word, and it depends on the second component. -/
example : delimitedWord (Nat.toDigits 10) delim (12, true) ≠ ['^', '1', '2'] ∧
    delimitedWord (Nat.toDigits 10) delim (12, true) ≠ ['1', '2', '-'] := by
  simp [delimitedWord, delim, Nat.toDigits_eq_ite]

/-- A unary body encoding: the codeword of `(3, false)` is `aaa-`. -/
example : delimitedWord (fun n => List.replicate n 'a') delim (3, false) =
    ['a', 'a', 'a', '-'] := by
  decide

/-- The body word of `0` under the unary encoding is empty, so the codeword is the delimiter. -/
example : delimitedWord (fun n => List.replicate n 'a') delim (0, true) = ['^'] := by
  decide

/-! ### `delimitedEncode` -/

/-- The encoding of `[(1, false), (12, true)]` is `1-12^`. -/
example : delimitedEncode (Nat.toDigits 10) delim [(1, false), (12, true)] =
    ['1', '-', '1', '2', '^'] := by
  simp [delimitedEncode, delimitedWord, delim, Nat.toDigits_eq_ite]

/-- The encoding follows the order of the list. -/
example : delimitedEncode (Nat.toDigits 10) delim [(12, true), (1, false)] =
    ['1', '2', '^', '1', '-'] := by
  simp [delimitedEncode, delimitedWord, delim, Nat.toDigits_eq_ite]

/-- The empty list has the empty encoding. -/
example : delimitedEncode (Nat.toDigits 10) delim [] = [] := by
  decide

/-- The unary encoding of `[(2, true), (1, false)]` is `aa^a-`. -/
example : delimitedEncode (fun n => List.replicate n 'a') delim [(2, true), (1, false)] =
    ['a', 'a', '^', 'a', '-'] := by
  decide

/-! ### The results on concrete codes -/

/-- The decimal codewords with the delimiters of the tests form a prefix-free code. -/
example : _root_.InformationTheory.IsPrefixFree
    (Set.range (delimitedWord (Nat.toDigits 10) delim)) :=
  isPrefixFree_range_delimitedWord (P := fun c => c.isDigit = true)
    (fun _ _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    (fun b h => by simp [delim_isDigit b] at h)

/-- A list whose decimal encoding is `1-` is the list `[(1, false)]`. -/
example (l : List (ℕ × Bool)) (h : delimitedEncode (Nat.toDigits 10) delim l = ['1', '-']) :
    l = [(1, false)] :=
  decimalEncode_injective delim_injective delim_isDigit
    (h.trans (by simp [delimitedEncode, delimitedWord, delim, Nat.toDigits_eq_ite]))

/-- The letter `^` occurs in the encoding of `[(1, false), (12, true)]`, the letter `3` does
not. -/
example : '^' ∈ delimitedEncode (Nat.toDigits 10) delim [(1, false), (12, true)] ∧
    '3' ∉ delimitedEncode (Nat.toDigits 10) delim [(1, false), (12, true)] := by
  simp [delimitedEncode, delimitedWord, delim, Nat.toDigits_eq_ite]

/-- With the digit `1` as the only delimiter letter, `[(1, ()), (1, ())]` and `[(111, ())]` have
the same encoding `1111`, so the encoding is not injective. -/
example : ¬ Function.Injective (delimitedEncode (Nat.toDigits 10) (fun _ : Unit => '1')) := by
  intro h
  have h' := @h [(1, ()), (1, ())] [(111, ())]
    (by simp [delimitedEncode, delimitedWord, Nat.toDigits_eq_ite])
  exact absurd h' (by decide)

end MathlibExtTest.InformationTheory.DelimitedCode
