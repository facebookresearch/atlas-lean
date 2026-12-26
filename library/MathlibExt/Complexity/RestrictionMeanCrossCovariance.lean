/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Covariance of two restriction means sees only nonempty frequencies of their overlap.**
Retain two possibly different coordinate blocks from a common uniform input. Average each
real score over a uniform completion of its own block. The covariance of the resulting means
is the sum of coefficient products over nonempty frequencies in the intersection. Its
diagonal is the variance of a random restriction mean; disjoint blocks have zero covariance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.6(a), p. 164, asks for the variance of the mean after fixing
a coordinate block uniformly; its hint is Corollary 3.22, p. 77. Exercise 3.28, p. 88, gives
the Fourier expansion of a block mean, and Proposition 1.16, p. 27, gives covariance as the sum
of coefficient products at nonempty frequencies; together they give the covariance of two block
means. -/
theorem restriction_mean_cross_covariance {n : ℕ} (f g : BoolCube n → ℝ) (A B : Finset (Fin n)) :
    let P := fun (h : BoolCube n → ℝ) (R : Finset (Fin n)) (x : BoolCube n) =>
      𝔼 y : BoolCube n,h (fun i => if i∈R then x i else y i)
    let cov := fun (h u : BoolCube n → ℝ) => (𝔼 x,h x*u x)-(𝔼 x,h x)*(𝔼 x,u x)
    cov (P f A) (P g B)=
      ∑ S : Finset (Fin n) with S≠∅ ∧ S⊆A ∩ B,boolFourierCoeff n f S*boolFourierCoeff n g S ∧
      cov (P f A) (P f A)=∑ S : Finset (Fin n) with S≠∅ ∧ S⊆A,boolFourierCoeff n f S^2 ∧
      (Disjoint A B → cov (P f A) (P g B)=0) := by
  classical
  intro P cov
  have proj h R x : P h R x=
      ∑ S : Finset (Fin n),(if S⊆R then boolFourierCoeff n h S else 0)*cubeChi n S x := by
    let mix := fun x y : BoolCube n => fun i => if i∈R then x i else y i
    have factor (S : Finset (Fin n)) y : cubeChi n S (mix x y)=
        cubeChi n (S ∩ R) x*cubeChi n (S \ R) y := by
      dsimp only [cubeChi]; rw [←prod_inter_mul_prod_sdiff S R]; congr 1
      · apply prod_congr rfl; intro i hi; simp [mix,(mem_inter.mp hi).2]
      · apply prod_congr rfl; intro i hi; simp [mix,(mem_sdiff.mp hi).2]
    have mean S : (𝔼 y,cubeChi n (S \ R) y)=if S⊆R then 1 else 0 := by
      rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]
      by_cases sub : S⊆R <;> simp [sdiff_eq_empty_iff_subset,sub]
    change (𝔼 y,h (mix x y))=_
    conv_lhs => enter [2,y]; rw [←sum_boolFourierCoeff_mul_cubeChi h (mix x y)]
    rw [expect_sum_comm]; apply sum_congr rfl; intro S _
    simp_rw [factor,←mul_assoc,←mul_expect,mean]; by_cases e : S⊆R <;> simp [e]
  have cf h R S : boolFourierCoeff n (P h R) S=if S⊆R then boolFourierCoeff n h S else 0 := by
    rw [funext (proj h R),boolFourierCoeff_sum_mul_cubeChi]
  have all h u R T : cov (P h R) (P u T)=
      ∑ S : Finset (Fin n) with S≠∅ ∧ S⊆R ∩ T,boolFourierCoeff n h S*boolFourierCoeff n u S := by
    dsimp only [cov]
    rw [expect_mul_eq_sum_boolFourierCoeff_mul,expect_eq_boolFourierCoeff_empty,
      expect_eq_boolFourierCoeff_empty]
    simp_rw [cf]; simp only [empty_subset,ite_true]; rw [sum_filter]
    let v := fun S => boolFourierCoeff n h S*boolFourierCoeff n u S
    have at0 : (∑ S : Finset (Fin n),if S=∅ then v S else 0)=v ∅ := by simp
    change _-v ∅=_; rw [←at0,←sum_sub_distrib]; apply sum_congr rfl; intro S _
    by_cases z : S=∅
    · subst S; simp [v]
    · by_cases l : S⊆R <;> by_cases r : S⊆T <;> simp [l,r,z,subset_inter_iff]
  refine ⟨all ..,?_,?_⟩
  · simpa [sq] using all f f A A
  · intro dis
    rw [all, Finset.disjoint_iff_inter_eq_empty.mp dis]
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨hne, hsub⟩ := (Finset.mem_filter.mp hS).2
    exact (hne (Finset.subset_empty.mp hsub)).elim

end BooleanCube
