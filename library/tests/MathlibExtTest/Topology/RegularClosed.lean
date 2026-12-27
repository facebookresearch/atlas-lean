/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.RegularClosed
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Tests for the Boolean algebra of regular closed sets -/

open Topology.RegularClosed Topology.RegularClosedWanted

namespace MathlibExtTest.Topology.RegularClosed

-- In `ℝ`, two closed intervals touching at a single point have empty Boolean meet,
-- while overlapping intervals meet in their closed overlap,
-- and `X ⊔ Xᶜ = ⊤` / `X ⊓ Xᶜ = ⊥`.
example :
    ∃ (_ : BooleanAlgebra {X : Set ℝ // IsRegularClosed X})
      (A B C : {X : Set ℝ // IsRegularClosed X}),
      A.1 = Set.Icc (0 : ℝ) 1 ∧ B.1 = Set.Icc (1 : ℝ) 2 ∧ C.1 = Set.Icc (1 / 2 : ℝ) 2 ∧
      (A ⊓ B).1 = ∅ ∧
      (A ⊓ C).1 = Set.Icc (1 / 2 : ℝ) 1 ∧
      (A ⊔ B).1 = Set.Icc (0 : ℝ) 2 ∧
      Aᶜ.1 = Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ) ∧
      A ⊓ Aᶜ = ⊥ ∧
      A ⊔ Aᶜ = ⊤ := by
  obtain ⟨ba, _, hsup, hinf, hcompl, hbot, htop⟩ := exists_booleanAlgebra_regularClosed ℝ
  let := ba
  have hA : IsRegularClosed (Set.Icc (0 : ℝ) 1) := by
    simp [IsRegularClosed, interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hB : IsRegularClosed (Set.Icc (1 : ℝ) 2) := by
    simp [IsRegularClosed, interior_Icc, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
  have hC : IsRegularClosed (Set.Icc (1 / 2 : ℝ) 2) := by
    simp only [IsRegularClosed, interior_Icc, closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 2)]
  let A : {X : Set ℝ // IsRegularClosed X} := ⟨Set.Icc 0 1, hA⟩
  let B : {X : Set ℝ // IsRegularClosed X} := ⟨Set.Icc 1 2, hB⟩
  let C : {X : Set ℝ // IsRegularClosed X} := ⟨Set.Icc (1 / 2) 2, hC⟩
  refine ⟨ba, A, B, C, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinf]
    have hAB : A.1 ∩ B.1 = {1} := by
      ext x
      simp only [A, B, Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro h; linarith
      · rintro rfl; exact ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    simp [rcInf, hAB, interior_singleton]
  · rw [hinf]
    have hAC : A.1 ∩ C.1 = Set.Icc (1 / 2 : ℝ) 1 := by
      ext x
      simp only [A, C, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, ⟨h1, by linarith⟩⟩
    simp only [rcInf, hAC, interior_Icc, closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  · rw [hsup]
    ext x
    simp only [A, B, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h0, h2⟩
      by_cases h1 : x ≤ 1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨le_of_not_ge h1, h2⟩
  · rw [hcompl]
    have hAc : (Set.Icc (0 : ℝ) 1)ᶜ = Set.Iio 0 ∪ Set.Ioi 1 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h
        by_contra h'
        push Not at h'
        exact h h'
      · rintro (h | h) ⟨h0, h1⟩ <;> linarith
    simp [rcCompl, A, hAc, closure_union, closure_Iio, closure_Ioi]
  · exact inf_compl_eq_bot
  · exact sup_compl_eq_top

-- Degenerate space `Empty`: `⊥ = ⊤`.
example :
    ∃ _ : BooleanAlgebra {X : Set Empty // IsRegularClosed X},
      (⊥ : {X : Set Empty // IsRegularClosed X}) = ⊤ := by
  obtain ⟨ba, _, _, _, _, hbot, htop⟩ := exists_booleanAlgebra_regularClosed Empty
  refine ⟨ba, Subtype.ext ?_⟩
  rw [hbot, htop]
  exact Set.eq_empty_of_isEmpty Set.univ |>.symm

-- Discrete two-point space `Bool`: proper non-trivial complement and `⊥ < A < ⊤`.
example :
    ∃ (_ : BooleanAlgebra {X : Set Bool // IsRegularClosed X})
      (A : {X : Set Bool // IsRegularClosed X}),
      A.1 = {true} ∧ Aᶜ.1 = {false} ∧ ⊥ < A ∧ A < ⊤ := by
  obtain ⟨ba, hle, _, _, hcompl, hbot, htop⟩ := exists_booleanAlgebra_regularClosed Bool
  let := ba
  have hA : IsRegularClosed ({true} : Set Bool) := by
    simp [IsRegularClosed, (isOpen_discrete _).interior_eq]
  let A : {X : Set Bool // IsRegularClosed X} := ⟨{true}, hA⟩
  refine ⟨ba, A, rfl, ?_, ?_, ?_⟩
  · rw [hcompl]
    simp [rcCompl, A]
  · refine lt_of_le_of_ne ?_ ?_
    · rw [hle, hbot]; exact Set.empty_subset _
    · intro h
      have : true ∈ (⊥ : {X : Set Bool // IsRegularClosed X}).1 := by rw [h]; trivial
      rw [hbot] at this
      exact this
  · refine lt_of_le_of_ne ?_ ?_
    · rw [hle, htop]; exact Set.subset_univ _
    · intro h
      have : false ∈ A.1 := by rw [h, htop]; trivial
      exact Bool.false_ne_true this

end MathlibExtTest.Topology.RegularClosed
