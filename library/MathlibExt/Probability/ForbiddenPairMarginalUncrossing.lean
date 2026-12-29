/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uncrossing forbidden cells in a capped joint law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, Vol. 7, Nos. 1–3 (2011), 1–336, published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan describes a weak source by an atom bound. Here the
compatibility of that bound with two changed structural zeros and fixed marginals is proved.
-/

@[expose] public section
namespace MathlibExt.Probability.ForbiddenPairMarginalUncrossing
open Finset Sum

private theorem strip {I : Type*} [Fintype I] (a b : I → ℝ) (C t : ℝ)
    (box : ∀ i, a i ∈ Set.Icc 0 C ∧ b i ∈ Set.Icc 0 C) (lo : 0 ≤ t) (hi : t ≤ ∑ i, (a i - b i)) :
    ∃ z : I → ℝ,(∑ i,z i)=t ∧ ∀ i,a i-z i∈Set.Icc 0 C ∧ b i+z i∈Set.Icc 0 C := by
  let u := fun i ↦ max 0 (a i-b i); let S := ∑ i,u i
  have hS : t≤S := hi.trans (sum_le_sum (fun i _ ↦ le_max_right ..))
  by_cases zero : S=0
  · refine ⟨fun _ ↦ 0,by simp; linarith,?_⟩; simpa using box
  · have pos : 0<S := lt_of_le_of_ne (lo.trans hS) (Ne.symm zero)
    let s := t/S; have rate : s∈Set.Icc 0 1 := ⟨div_nonneg lo pos.le,(div_le_one pos).mpr hS⟩
    refine ⟨fun i ↦ s*u i,?_,?_⟩
    · rw [←mul_sum]; exact div_mul_cancel₀ _ zero
    · intro i; have low := mul_nonneg rate.1 (le_max_left 0 (a i-b i))
      have high := mul_le_of_le_one_left (le_max_left 0 (a i-b i)) rate.2
      have B := box i; dsimp only [u]; rcases le_total (a i) (b i) with l|l
      · rw [max_eq_left (sub_nonpos.mpr l),mul_zero]; simpa using B
      · rw [max_eq_right (sub_nonneg.mpr l)] at low high ⊢
        exact ⟨⟨by linarith only [high,B.2.1],by linarith only [low,B.1.2]⟩,
          ⟨by linarith only [low,B.2.1],by linarith only [high,B.1.2]⟩⟩

private theorem cols {I J : Type*} [Fintype I] [Fintype J]
    (W : (Bool ⊕ I) → (Bool ⊕ J) → ℝ) (C : ℝ) (box : ∀ i j, W i j ∈ Set.Icc 0 C)
    (z₀ : W (inl false) (inl false) = 0) (z₁ : W (inl true) (inl true) = 0)
    (ord : (∑ i, W i (inl true)) ≤ ∑ i, W i (inl false))
    (xy : W (inl true) (inl false) ≤ W (inl false) (inl true)) :
    ∃ U : (Bool ⊕ I) → (Bool ⊕ J) → ℝ, (∀ i j,U i j∈Set.Icc 0 C) ∧
      (∀ i,(∑ j,U i j)=∑ j,W i j) ∧ (∀ j,(∑ i,U i j)=∑ i,W i j) ∧
      U (inl false) (inl true)=0 ∧ U (inl true) (inl false)=0 ∧
      ∀ i j,U (inr i) (inr j)=W (inr i) (inr j) := by
  let a := fun i : I ↦ W (inr i) (inl false); let b := fun i : I ↦ W (inr i) (inl true)
  let x := W (inl false) (inl true); let y := W (inl true) (inl false)
  have need : x-y≤∑ i,(a i-b i) := by
    simp only [Fintype.sum_sum_type,Fintype.sum_bool,z₀,z₁,add_zero,zero_add] at ord
    rw [sum_sub_distrib]; dsimp only [x,y,a,b]; linarith only [ord]
  obtain ⟨z,amount,cap⟩ := strip a b C (x-y) (fun i ↦ ⟨box _ _,box _ _⟩) (sub_nonneg.mpr xy) need
  let U : (Bool ⊕ I) → (Bool ⊕ J) → ℝ
    | inl i,inl j => W (inl i) (inl (!j))
    | inr i,inl false => a i-z i
    | inr i,inl true => b i+z i
    | i,j => W i j
  refine ⟨U,?_,?_,?_,z₀,z₁,fun _ _ ↦ rfl⟩
  · intro i j; cases i with
    | inl i => cases j <;> exact box _ _
    | inr i => cases j with
               | inr j => exact box _ _
               | inl j =>
                 cases j with
                 | false => exact (cap i).1
                 | true => exact (cap i).2
  · intro i; rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool]
    cases i with
    | inl i => simp only [U,Bool.not_true,Bool.not_false]; ring
    | inr i => dsimp only [U,a,b]; ring
  · intro j; cases j with
    | inr j => apply sum_congr rfl; intro i _; cases i <;> rfl
    | inl j => cases j <;> simp only
        [Fintype.sum_sum_type,Fintype.sum_bool,U,Bool.not_true,Bool.not_false,
                  sum_add_distrib,sum_sub_distrib,amount,z₀,z₁,a,b,x,y] <;> ring

/-- **Oppositely matching two forbidden cells preserves feasibility under the same atom ceiling.**
Take a finite joint mass table in $[0,C]$, with two distinguished rows and two
distinguished columns, ordered heavier then lighter by their respective totals.
Suppose the two aligned distinguished cells are zero. There exists another table
in $[0,C]$ with the same row and column masses and zeros at both crossed cells.
All cells outside the union of these two rows and two columns stay unchanged.
Normalization to total one is optional, and ties and zero margins are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, Vol. 7, Nos. 1–3 (2011), 1–336, published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan bounds individual atom probabilities of a source. Here
structural zeros are moved while preserving both margins and the original ceiling. -/
theorem uncross {I J : Type*} [Fintype I] [Fintype J]
    (W : (Bool ⊕ I) → (Bool ⊕ J) → ℝ) (C : ℝ) (box : ∀ i j, W i j ∈ Set.Icc 0 C)
    (z₀ : W (inl false) (inl false) = 0) (z₁ : W (inl true) (inl true) = 0)
    (rows : (∑ j, W (inl true) j) ≤ ∑ j, W (inl false) j)
    (columns : (∑ i, W i (inl true)) ≤ ∑ i, W i (inl false)) :
    ∃ U : (Bool ⊕ I) → (Bool ⊕ J) → ℝ, (∀ i j,U i j∈Set.Icc 0 C) ∧
      (∀ i,(∑ j,U i j)=∑ j,W i j) ∧ (∀ j,(∑ i,U i j)=∑ i,W i j) ∧
      U (inl false) (inl true)=0 ∧ U (inl true) (inl false)=0 ∧
      ∀ i j,U (inr i) (inr j)=W (inr i) (inr j) := by
  rcases le_total (W (inl true) (inl false)) (W (inl false) (inl true)) with le|ge
  · exact cols W C box z₀ z₁ columns le
  · obtain ⟨V,ok,vr,vc,v₀,v₁,other⟩ := cols (fun j i ↦ W i j) C (fun j i ↦ box i j) z₀ z₁ rows ge
    exact ⟨fun i j ↦ V j i,fun i j ↦ ok j i,vc,vr,v₁,v₀,fun i j ↦ other j i⟩

end MathlibExt.Probability.ForbiddenPairMarginalUncrossing
