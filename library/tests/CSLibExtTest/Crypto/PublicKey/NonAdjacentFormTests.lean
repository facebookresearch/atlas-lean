/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.NonAdjacentForm

/-!
# Non-adjacent form tests

Galbraith's worked example `a = 91` (Examples 11.1.3 and 11.1.5 of *Mathematics of Public Key
Cryptography*, Chapter 11 in the author's version 2.0), computed both by the right-to-left
algorithm and as `((3a) - (a)) / 2`; the four values of his Exercise 11.1.6; negative inputs and
`0`; and lists that fail each condition of `IsNAF`, so that none of them is idle.
-/

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.NonAdjacentForm

/-! ### The definition -/

example : IsNAF 91 [-1, 0, -1, 0, 0, -1, 0, 1] := by decide

example : IsNAF 0 [] := by decide

/- Trailing zeros are allowed, as in Galbraith's definition: only the length needs a nonzero last
digit. -/
example : IsNAF 1 [1, 0, 0] := by decide

/- Each condition matters: the binary expansion `[1, 1]` of `3` has two adjacent nonzero digits,
`[3]` has a digit outside `{-1, 0, 1}`, and `[1, 0, 1]` represents `5`. -/
example : ¬IsNAF 3 [1, 1] := by decide

example : ¬IsNAF 3 [3] := by decide

example : ¬IsNAF 3 [1, 0, 1] := by decide

example : IsNAF 3 [-1, 0, 1] := by decide

/-! ### The right-to-left algorithm -/

/- Galbraith, Example 11.1.3: the NAF of `91` is `1 0 -1 0 0 -1 0 -1`, most significant digit
first. -/
example : naf 91 = [-1, 0, -1, 0, 0, -1, 0, 1] := by
  simp [naf_of_ne_zero, nafDigit]

example : naf 0 = [] := naf_zero

example : naf 1 = [1] := by
  simp [naf_of_ne_zero, nafDigit]

example : naf (-1) = [-1] := by
  simp [naf_of_ne_zero, nafDigit]

example : naf (-91) = [1, 0, 1, 0, 0, 1, 0, -1] := by
  simp [naf_of_ne_zero, nafDigit]

/- Galbraith, Exercise 11.1.6. -/
example : naf 100 = [0, 0, 1, 0, 0, -1, 0, 1] := by
  simp [naf_of_ne_zero, nafDigit]

example : naf 201 = [1, 0, 0, 1, 0, 0, -1, 0, 1] := by
  simp [naf_of_ne_zero, nafDigit]

example : naf 302 = [0, -1, 0, 0, -1, 0, 1, 0, 1] := by
  simp [naf_of_ne_zero, nafDigit]

example : naf 403 = [-1, 0, 1, 0, 1, 0, 0, -1, 0, 1] := by
  simp [naf_of_ne_zero, nafDigit]

example : IsNAF 403 (naf 403) := (isNAF_naf 403).1

example (a : ℤ) : ∃ ds, IsNAF a ds ∧ ∀ h : ds ≠ [], ds.getLast h ≠ 0 :=
  ⟨naf a, isNAF_naf a⟩

/-! ### Negation -/

example : IsNAF (-91) [1, 0, 1, 0, 0, 1, 0, -1] := by
  simpa using (show IsNAF 91 [-1, 0, -1, 0, 0, -1, 0, 1] by decide).neg

/-! ### The signed expansion `((3a) - (a)) / 2` -/

/- Galbraith, Example 11.1.5: `3 * 91 = 273 = (100010001)₂`, `91 = (1011011)₂`, and their
digitwise difference `1 0 -1 0 0 -1 0 -1 0`, without its least significant digit, is the NAF of
`91`. -/
example : threeMulSubDigits 91 = [-1, 0, -1, 0, 0, -1, 0, 1] := by
  norm_num [threeMulSubDigits, List.range_succ]

example : threeMulSubDigits 0 = [] := by
  simp [threeMulSubDigits]

example : threeMulSubDigits 403 = naf 403 := (isNAF_threeMulSubDigits 403).2

example : IsNAF 403 (threeMulSubDigits 403) := (isNAF_threeMulSubDigits 403).1

end Cslib.Crypto.PublicKey.NonAdjacentForm
