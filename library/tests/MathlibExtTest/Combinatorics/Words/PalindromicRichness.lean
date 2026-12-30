/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.PalindromicRotations
import MathlibExt.Combinatorics.Words.RichCompleteReturns
import MathlibExt.Combinatorics.Words.RichPalindromicClosure

namespace MathlibExtTest.Combinatorics.Words.PalindromicRichness

open List MetaMathlibExt

example : Palindrome (([0, 1, 1, 0] : List ℕ).rotate 2) := by
  have hw : IsPrimitiveWord ([0, 1, 1, 0] : List ℕ) :=
    isPrimitiveWord_iff_nodup_cyclicPermutations.mpr (by decide)
  exact ((palindromic_rotations_of_primitive hw (by decide)).1 2 (by decide)).mpr (by decide)

variable {α : Type*}

open Classical in
example : ((NewFactors.factors ([] : List α)).filter Palindrome).card = 1 := by
  apply (card_palindromic_factors_le_and_eq_iff ([] : List α)).2.mpr
  simp

-- The two copies of aa in aaa overlap at the middle letter.
open Classical in
example (a : α) (w : List α) (h : ((NewFactors.factors w).filter Palindrome).card = w.length + 1)
    (hw : [a, a, a] <:+: w) : Palindrome [a, a, a] := by
  apply (rich_iff_palindromic_complete_returns w).mp h _ hw [a, a] (by simp)
    (Palindrome.cons_concat a Palindrome.nil) (by simp) ⟨[a], rfl⟩ ⟨[a], rfl⟩
  intro i hi hj
  simp at hj
  omega

-- A nonpalindromic complete return to a single letter rules out richness.
open Classical in
example (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((NewFactors.factors [a, b, c, a]).filter Palindrome).card ≠ 5 := by
  intro h
  have pal := (rich_iff_palindromic_complete_returns [a, b, c, a]).mp h _ (infix_refl _)
    [a] (by simp) (.singleton a) (by simp) ⟨[b, c, a], rfl⟩ ⟨[a, b, c], rfl⟩
  have eq := (pal (by
    intro i hi hj
    simp at hj
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simp [hab, hac])).reverse_eq
  simp [hbc] at eq

open Classical in
example (w : List α) (h : ((NewFactors.factors w).filter Palindrome).card = w.length + 1) :
    ∃ v, w <+: v ∧ v.Palindrome ∧ ((NewFactors.factors v).filter Palindrome).card = v.length + 1 := by
  obtain ⟨u, _, _, _, _, hp, hmin⟩ := exists_shortest_palindromic_closure w
  refine ⟨w ++ u.reverse, prefix_append .., hp,
    rich_of_shortest_palindromic_closure h (prefix_append ..) hp ?_⟩
  intro z hz hpal
  rcases hmin z hz hpal with rfl | hlt
  · exact le_rfl
  · exact hlt.le

end MathlibExtTest.Combinatorics.Words.PalindromicRichness
