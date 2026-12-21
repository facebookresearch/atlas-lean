/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumDigitSums
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindrome

/-! # Common prefixes across upper Wythoff unsum markers

Within each repeated pair the two words agree. Between pairs the next Fibonacci palindrome
keeps the old one without its last digit, but has strictly larger digit sum.
-/

namespace MetaMathlibExt

private lemma next_palindrome {k : ℕ} {V : List ℕ}
    (h : upperWythoffUnsumPalindrome (k + 1) = (3 :: V) ++ [3]) :
    3 :: V <+: upperWythoffUnsumPalindrome (k + 2) := by
  have hk : 2 ≤ k + 1 := by
    by_contra! ht
    obtain rfl : k = 0 := by omega
    rw [Nat.zero_add, upperWythoffUnsumPalindrome_one] at h
    have := congrArg List.length h
    simp at this
  obtain ⟨odd, even, _⟩ := upperWythoffUnsumPalindrome_succ.1 (k + 1) hk
  rcases Nat.even_or_odd (k + 1) with he | ho
  · rw [even he, h]; simp only [List.cons_append, List.tail_cons, List.dropLast_concat]
    exact ⟨_, rfl⟩
  · rw [odd ho, h, List.append_assoc]
    exact (List.prefix_append _ [3]).trans (List.prefix_append _ _)

/-- **A word $3V3$ between markers is followed by a word starting with $3V$.** Let $V$ be a
finite word of natural numbers, and suppose that the $j$-th word between markers of the unsum
gap sequence is $3V3$. Then $3V$ is a prefix of the $(j+1)$-th word between markers, and if the
$(j+1)$-th word has the same digit sum as the $j$-th word, then the two words are equal.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 6 (`jis-2025-25.3.8-lem-6`). -/
public theorem upperWythoffUnsumWord_prefix_next {j : ℕ} {V : List ℕ}
    (h : upperWythoffUnsumWord j = 3 :: V ++ [3]) :
    (3 :: V) <+: upperWythoffUnsumWord (j + 1) ∧
      ((upperWythoffUnsumWord (j + 1)).sum = (upperWythoffUnsumWord j).sum →
        upperWythoffUnsumWord (j + 1) = upperWythoffUnsumWord j) := by
  let k := j / 2
  have even : upperWythoffUnsumWord (2 * k) = upperWythoffUnsumPalindrome (k + 1) := by
    rw [upperWythoffUnsumPalindrome, show 2 * (k + 1) - 2 = 2 * k by omega]
  rcases (show j = 2 * k ∨ j = 2 * k + 1 by dsimp [k]; omega) with he | ho
  · have eq : upperWythoffUnsumWord (j + 1) = upperWythoffUnsumWord j := by
      rw [he]; exact upperWythoffUnsumWord_odd_eq_even k
    exact ⟨eq ▸ h ▸ List.prefix_append _ [3], fun _ ↦ eq⟩
  · have old : upperWythoffUnsumWord j = upperWythoffUnsumPalindrome (k + 1) := by
      rw [ho, upperWythoffUnsumWord_odd_eq_even, even]
    have new : upperWythoffUnsumWord (j + 1) = upperWythoffUnsumPalindrome (k + 2) := by
      rw [upperWythoffUnsumPalindrome, show 2 * (k + 2) - 2 = j + 1 by omega]
    refine ⟨new ▸ next_palindrome (old.symm.trans h), ?_⟩
    have s₀ := upperWythoffUnsumWord_sum_add_two j
    have s₁ := upperWythoffUnsumWord_sum_add_two (j + 1)
    have lt := Nat.fib_lt_fib_succ (by omega : 2 ≤ k + 5)
    change _ = Nat.fib (k + 5) at s₀
    rw [show (j + 1) / 2 + 5 = k + 5 + 1 by omega] at s₁
    omega

end MetaMathlibExt
