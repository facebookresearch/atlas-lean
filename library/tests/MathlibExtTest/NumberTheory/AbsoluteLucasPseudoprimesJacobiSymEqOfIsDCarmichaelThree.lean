/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesJacobiSymEqOfIsDCarmichaelThree

/-! # Tests for the Jacobi signs of three-prime absolute Lucas pseudoprimes -/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesJacobiSymEqOfIsDCarmichaelThree

open MetaMathlibExt

private lemma primeFactorsList_of_sorted {n : ℕ} {l : List ℕ} (hprod : l.prod = n)
    (hprime : ∀ p ∈ l, Nat.Prime p) (hsort : l.SortedLE) : n.primeFactorsList = l :=
  (List.Perm.eq_of_sortedLE hsort (Nat.primeFactorsList_sorted n)
    (Nat.primeFactorsList_unique hprod hprime)).symm

example {D : ℤ} (h : IsDCarmichael D 105) : jacobiSym D 105 = 1 := by
  have hfac : (105 : ℕ).primeFactorsList = [3, 5, 7] := by
    refine primeFactorsList_of_sorted (l := [3, 5, 7]) rfl ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hcard : (105 : ℕ).primeFactors.card = 3 := by
    rw [← Nat.toFinset_factors, hfac]
    decide
  have hsf : Squarefree (105 : ℕ) := by
    apply (Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr
    rw [hfac]
    decide
  have hsig : IsSignatureCarmichael [-1, 1, -1] 105 := by
    apply (isSignatureCarmichael_iff (by simp) (by decide) (by decide)).mpr
    refine ⟨hsf, ?_⟩
    rw [hfac]
    decide
  have h₄₁ : IsDCarmichael 41 105 := by
    apply hsig.2.2.2.2.2 41 (by decide)
    rw [hfac]
    norm_num
  calc
    jacobiSym D 105 = jacobiSym 41 105 := jacobiSym_eq_of_isDCarmichael_three hcard h h₄₁
    _ = 1 := by norm_num

example {D : ℤ} (h : IsDCarmichael D 195) : jacobiSym D 195 = -1 := by
  have hfac : (195 : ℕ).primeFactorsList = [3, 5, 13] := by
    refine primeFactorsList_of_sorted (l := [3, 5, 13]) rfl ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hcard : (195 : ℕ).primeFactors.card = 3 := by
    rw [← Nat.toFinset_factors, hfac]
    decide
  have hsf : Squarefree (195 : ℕ) := by
    apply (Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr
    rw [hfac]
    decide
  have hsig : IsSignatureCarmichael [1, 1, -1] 195 := by
    apply (isSignatureCarmichael_iff (by simp) (by decide) (by decide)).mpr
    refine ⟨hsf, ?_⟩
    rw [hfac]
    decide
  have h₇₆ : IsDCarmichael 76 195 := by
    apply hsig.2.2.2.2.2 76 (by decide)
    rw [hfac]
    norm_num
  calc
    jacobiSym D 195 = jacobiSym 76 195 := jacobiSym_eq_of_isDCarmichael_three hcard h h₇₆
    _ = -1 := by norm_num

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesJacobiSymEqOfIsDCarmichaelThree
