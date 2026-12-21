/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedPalindrome

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private def colored (n : ℕ) (l : List (ℕ × ℕ))
    (h : (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ 1 ∧ p.2 ≠ 1 + 1) ∧
      (l.map Prod.fst).sum = n) : ColorCompProhibited 1 n :=
  ⟨l, h⟩

private def palindrome (n : ℕ) (l : List ℕ) (hs : l.sum = 2 * n - 5)
    (hp : ∀ k ∈ l, 0 < k) (ht : ∀ k ∈ l, k ≠ 2) (hr : l = l.reverse)
    (ho : Odd l.length) : OddPalindromeComposition (2 * n - 5) :=
  ⟨⟨l, hp _, hs⟩, ht, hr, ho⟩

example : IsEmpty (ColorCompProhibited 1 1) := smallColorEmpty 1 (by decide) (by decide)
example : IsEmpty (ColorCompProhibited 1 2) := smallColorEmpty 2 (by decide) (by decide)
example : IsEmpty (OddPalindromeComposition (2 * 1 - 5)) := smallPalindromeEmpty 1 (by decide)
example : IsEmpty (OddPalindromeComposition (2 * 2 - 5)) := smallPalindromeEmpty 2 (by decide)

-- The smallest nonempty case has center 1 and no parts on either side.
example : (prohibitedPalindromeEquiv 3 (by decide) (colored 3 [(3, 3)] (by decide))).val.blocks =
    [1] := rfl
example : ((prohibitedPalindromeEquiv 3 (by decide)).symm
    (palindrome 3 [1] (by decide) (by decide) (by decide) rfl ⟨0, rfl⟩)).val = [(3, 3)] := rfl

-- At weight 4, a trailing one and an increased color give different palindromes.
example : (prohibitedPalindromeEquiv 4 (by decide) (colored 4 [(4, 3)] (by decide))).val.blocks =
    [1, 1, 1] := rfl
example : ((prohibitedPalindromeEquiv 4 (by decide)).symm
    (palindrome 4 [1, 1, 1] (by decide) (by decide) (by decide) rfl ⟨1, rfl⟩)).val = [(4, 3)] := rfl
example : (prohibitedPalindromeEquiv 4 (by decide) (colored 4 [(4, 4)] (by decide))).val.blocks =
    [3] := rfl
example : ((prohibitedPalindromeEquiv 4 (by decide)).symm
    (palindrome 4 [3] (by decide) (by decide) (by decide) rfl ⟨0, rfl⟩)).val = [(4, 4)] := rfl

-- The two displayed colored parts from Hopkins and Wang, Figure 10, with no further parts.
private def figurePalindrome : List ℕ := [1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 1]

example : figurePalindrome.sum = 17 := rfl
example : (prohibitedPalindromeEquiv 11 (by decide)
    (colored 11 [(5, 4), (6, 3)] (by decide))).val.blocks = figurePalindrome := rfl
example : ((prohibitedPalindromeEquiv 11 (by decide)).symm
    (palindrome 11 figurePalindrome (by decide) (by decide) (by decide) rfl ⟨5, rfl⟩)).val =
    [(5, 4), (6, 3)] := rfl
