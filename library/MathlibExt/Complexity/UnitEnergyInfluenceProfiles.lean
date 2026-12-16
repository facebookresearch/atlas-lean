/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real

open scoped BigOperators

/-- **Every vector of unit-interval entries is a unit-energy influence profile.**
A real table of uniform mean square one has each coordinate influence in $[0,1]$. Conversely,
for any such vector $p$ there is a realizing table: its squared coefficients are exactly
the probabilities of the independent random subset with inclusion probabilities $p_i$.
This construction does not assert that the table takes only sign values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.20, p. 48, identifies influence with the sum of squared
coefficients containing the coordinate. The exact feasible region of all coordinate influences
at unit energy and a realization having product-law squared coefficients are proved here for
real, not sign-valued, scores. -/
theorem unit_energy_influence_profiles {n : ℕ} (p : Fin n → ℝ) :
    let W := fun S : Finset (Fin n) => (∏ i∈S,p i)*∏ i∈univ \ S,(1-p i)
    ((∃ f : BoolCube n → ℝ,(𝔼 x,f x^2)=1 ∧ ∀ i,boolInfluence f i=p i) ↔
      ∀ i,p i ∈ Set.Icc 0 1) ∧ ((∀ i,p i ∈ Set.Icc 0 1) →
      ∃ f : BoolCube n → ℝ,(𝔼 x,f x^2)=1 ∧ (∀ i,boolInfluence f i=p i) ∧
        ∀ S,boolFourierCoeff n f S^2=W S) := by
  classical
  intro W
  have build (hp : ∀ i,p i ∈ Set.Icc 0 1) : ∃ f : BoolCube n → ℝ,
      (𝔼 x,f x^2)=1 ∧ (∀ i,boolInfluence f i=p i) ∧ ∀ S,boolFourierCoeff n f S^2=W S := by
    let f := fun x => ∑ S,sqrt (W S)*cubeChi n S x
    have w S : 0 ≤ W S := mul_nonneg (prod_nonneg fun i _ => (hp i).1)
      (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)
    have cf S : boolFourierCoeff n f S^2=W S := by
      rw [show boolFourierCoeff n f S=sqrt (W S) from
        boolFourierCoeff_sum_mul_cubeChi ..,sq_sqrt (w S)]
    have gen (q : Fin n → ℝ) :
        (∑ S : Finset (Fin n),(∏ j∈S,p j)*∏ j∈univ \ S,q j)=∏ j,(p j+q j) := by
      rw [prod_add,powerset_univ]
    have unit : (𝔼 x,f x^2)=1 := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [cf]; dsimp only [W]; rw [gen]; simp
    have marg i : boolInfluence f i=p i := by
      rw [boolInfluence_eq_sum_sq,sum_filter]; simp_rw [cf]
      let q := fun j => if j=i then 0 else 1-p j
      have mask S : (if i∈S then W S else 0)=(∏ j∈S,p j)*∏ j∈univ \ S,q j := by
        by_cases hi : i∈S
        · rw [ite_eq_left hi]; dsimp only [W]; congr 1; apply prod_congr rfl; intro j hj
          exact (ite_eq_right (show j≠i from fun e => (mem_sdiff.mp hj).2 (e ▸ hi))).symm
        · rw [ite_eq_right hi,prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hi⟩) (by simp [q]),mul_zero]
      simp_rw [mask]; rw [gen]
      have e j : p j+q j=if j=i then p j else 1 := by dsimp [q]; split_ifs <;> ring
      simp_rw [e]; simp
    exact (show ∃ f : BoolCube n → ℝ,(𝔼 x,f x^2)=1 ∧ (∀ i,boolInfluence f i=p i) ∧
      ∀ S,boolFourierCoeff n f S^2=W S from ⟨f,unit,marg,cf⟩)
  refine ⟨⟨?_,?_⟩,build⟩
  · rintro ⟨f,unit,h⟩ i; rw [←h]; refine ⟨boolInfluence_nonneg ..,?_⟩
    rw [←unit,expect_sq_eq_sum_boolFourierCoeff_sq,boolInfluence_eq_sum_sq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  · intro hp; obtain ⟨f,unit,marg,_⟩ := build hp; exact ⟨f,unit,marg⟩

end BooleanCube
