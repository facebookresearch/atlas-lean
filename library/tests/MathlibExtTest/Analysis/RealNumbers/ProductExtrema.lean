/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.ProductExtrema

/-! # Products with missing endpoints and a zero factor -/

open Set Bornology Real
open scoped Pointwise

namespace ProductExtremaTest

private abbrev A : Set ℝ := Ioo 1 2
private lemma hA : A.Nonempty := ⟨3 / 2, by norm_num [A, mem_Ioo]⟩
private lemma bA : IsBounded A := Metric.isBounded_Ioo _ _
private lemma pA : ∀ x ∈ A, 0 ≤ x := fun _ hx ↦ zero_le_one.trans hx.1.le
private lemma supA : sSup A = 2 := csSup_Ioo (by norm_num)
private lemma infA : sInf A = 1 := csInf_Ioo (by norm_num)

private lemma product_bounds : IsBounded (A * A) ∧ sSup (A * A) = 4 ∧ sInf (A * A) = 1 := by
  simpa only [supA, infA, one_mul, show (2 : ℝ) * 2 = 4 by norm_num] using
    bounded_and_extrema_mul_of_nonneg hA hA bA bA pA pA

-- The formulas compute 1 and 4 even though neither belongs to the product set.
example : sSup (A * A) ∉ A * A ∧ sInf (A * A) ∉ A * A := by
  constructor
  · intro hm
    rcases (sSup_mem_mul_iff_of_nonneg hA hA bA bA pA pA).mp hm with hz | ⟨hs, _⟩
    · linarith [product_bounds.2.1]
    · rw [supA] at hs
      exact (lt_irrefl (2 : ℝ)) hs.2
  · intro hm
    have hzero : (0 : ℝ) ∉ A := by norm_num [A, mem_Ioo]
    rcases (sInf_mem_mul_iff_of_nonneg hA hA bA bA pA pA).mp hm with hz | hz | ⟨hs, _⟩
    · exact hzero hz
    · exact hzero hz
    · rw [infA] at hs
      exact (lt_irrefl (1 : ℝ)) hs.1

-- A singleton zero factor makes both endpoints attainable despite the open other factor.
example : sSup (({0} : Set ℝ) * A) ∈ ({0} : Set ℝ) * A ∧
    sInf (({0} : Set ℝ) * A) ∈ ({0} : Set ℝ) * A := by
  have hz : ∀ x ∈ ({0} : Set ℝ), 0 ≤ x := by simp
  have hsup := (bounded_and_extrema_mul_of_nonneg (singleton_nonempty 0) hA
    isBounded_singleton bA hz pA).2.1
  constructor
  · apply (sSup_mem_mul_iff_of_nonneg (singleton_nonempty 0) hA isBounded_singleton bA hz pA).mpr
    exact Or.inl (hsup.trans (by rw [csSup_singleton, zero_mul]))
  · apply (sInf_mem_mul_iff_of_nonneg (singleton_nonempty 0) hA isBounded_singleton bA hz pA).mpr
    exact Or.inl (mem_singleton 0)

-- The positive factors need not be intervals: {1,3} has a gap, but its maximum is attained.
example : sSup (({1, 3} : Set ℝ) * {1, 3}) ∈ ({1, 3} : Set ℝ) * {1, 3} := by
  let S : Set ℝ := {1, 3}
  have hne : S.Nonempty := ⟨1, by simp [S]⟩
  have hb : IsBounded S := (show S.Finite by simp [S]).isBounded
  have hp : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    rcases (show x = 1 ∨ x = 3 by simpa [S] using hx) with rfl | rfl <;> norm_num
  have hmax : IsGreatest S 3 := by
    refine ⟨by simp [S], fun x hx ↦ ?_⟩
    rcases (show x = 1 ∨ x = 3 by simpa [S] using hx) with rfl | rfl <;> norm_num
  exact (sSup_mem_mul_iff_of_nonneg hne hne hb hb hp hp).mpr
    (Or.inr ⟨hmax.csSup_eq.symm ▸ hmax.1, hmax.csSup_eq.symm ▸ hmax.1⟩)

end ProductExtremaTest
