/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesRightSpecialCountRegular
import Mathlib.RingTheory.Finiteness.Basic

/-! # Right-special factor count checks -/

open MetaMathlibExt

private def singleOne (n : ℕ) : Bool := decide (n = 0)

private theorem singleOne_complexity (n : ℕ) :
    wordFactorComplexity singleOne n = if n = 0 then 1 else 2 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [wordFactorComplexity_zero]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hset : InfiniteWord.factorSet singleOne n =
        {InfiniteWord.factor singleOne n 0, InfiniteWord.factor singleOne n 1} := by
      ext u
      simp only [InfiniteWord.mem_factorSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rcases i with _ | i
        · exact Or.inl rfl
        · right
          funext j
          simp [InfiniteWord.factor_apply, singleOne]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hne : InfiniteWord.factor singleOne n 0 ≠ InfiniteWord.factor singleOne n 1 := by
      intro h
      have hh := congrFun h ⟨0, hnpos⟩
      simp [InfiniteWord.factor_apply, singleOne] at hh
    simp [wordFactorComplexity, hset, hne, hn]

private theorem singleOne_automatic : IsKAutomaticSequence 2 singleOne := by
  classical
  apply (isKAutomatic_iff_isKAutomaticSequence 2 singleOne).1
  refine ⟨by decide, ?_⟩
  have hfin : (kKernel 2 singleOne).Finite := by
    apply (Set.toFinite ({singleOne, fun _ : ℕ => false} : Set (ℕ → Bool))).subset
    rintro g ⟨e, i, hi, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h : i = 0
    · left
      subst i
      funext n
      simp [singleOne]
    · right
      funext n
      simp [singleOne, h]
  exact hfin.to_subtype

private theorem singleOne_rightSpecial_count (n : ℕ) :
    (rightSpecialFactors singleOne n).ncard = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have hset : rightSpecialFactors singleOne 0 = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      intro b
      cases b
      · refine ⟨1, funext fun j => ?_⟩
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl
      · refine ⟨0, funext fun j => ?_⟩
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl
    rw [hset, Set.ncard_univ]
    simp
  · have h := wordFactorComplexity_succ_eq_add_rightSpecial singleOne n
      (Nat.pos_of_ne_zero hn)
    simp only [singleOne_complexity, ite_eq_right hn, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte] at h
    simp only [ite_eq_right hn]
    omega

example : IsKAutomaticSequence 2 singleOne := singleOne_automatic

-- The integer count is nonzero at zero and vanishes at all positive lengths.
example : IsKRegularSequence 2 (fun n => ((rightSpecialFactors singleOne n).ncard : ℤ)) :=
  (rightSpecial_count_regular 2 singleOne singleOne_automatic).1

-- The bounded branch is used with a sharp, nonzero bound.
example : IsKAutomaticSequence 2
    (fun n => Fin.ofNat 2 (rightSpecialFactors singleOne n).ncard) := by
  apply (rightSpecial_count_regular 2 singleOne singleOne_automatic).2 1
  intro n
  rw [singleOne_rightSpecial_count]
  split <;> omega

example (C : ℕ) (hC : 1 ≤ C) : IsKAutomaticSequence 2
    (fun n => Fin.ofNat (C + 1) (rightSpecialFactors singleOne n).ncard) := by
  apply (rightSpecial_count_regular 2 singleOne singleOne_automatic).2 C
  intro n
  rw [singleOne_rightSpecial_count]
  split <;> omega

example : (rightSpecialFactors singleOne 0).ncard = 1 := by
  simp [singleOne_rightSpecial_count]

example (n : ℕ) : (rightSpecialFactors singleOne (n + 1)).ncard = 0 := by
  simp [singleOne_rightSpecial_count]

example : (Fin.ofNat 2 (rightSpecialFactors singleOne 0).ncard).val = 1 := by
  simp [singleOne_rightSpecial_count, Fin.ofNat]

example (n : ℕ) : (Fin.ofNat 2 (rightSpecialFactors singleOne (n + 1)).ncard).val = 0 := by
  simp [singleOne_rightSpecial_count, Fin.ofNat]
