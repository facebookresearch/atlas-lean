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
open scoped BigOperators
open Finset

/-- **A coordinate reveal adds exactly the Walsh energy that becomes observable.**
On a finite fair cube let $P_J f$ keep the Walsh terms indexed by subsets of $J$. This
score depends only on the bits in $J$, and its average against every test of those bits
agrees with that of $f$. If $A\subseteq B$, the increment $P_B f-P_A f$ has mean zero
against each earlier test. Its mean square is the sum of squared coefficients indexed by
subsets of $B$ that were not subsets of $A$. Tests may be arbitrary real scores.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition. Exercise 3.28, p. 88 (not read; unverified), and Proposition 8.19,
pp. 212–213 (not read; unverified), give the projection
$f^{\subseteq J}=\sum_{S\subseteq J}\hat f(S)\chi_S$; Lemma 8.34, p. 217 (not read; unverified),
gives its test identity; Theorem 8.35(3)–(5), p. 218 (not read; unverified), with
$f^{=S}=\hat f(S)\chi_S$ on the cube, p. 216 (not read; unverified), gives the increment's
mean-zero property and its energy identity for any $A\subseteq B$. Exercise 8.17(a–b), p. 237,
is the case $A=[t-1]$, $B=[t]$. Other product alphabets are not covered. -/
theorem walsh_reveal_difference {n : ℕ} (f : BoolCube n → ℝ) (A B : Finset (Fin n))
    (hab : A ⊆ B) :
    let c := boolFourierCoeff n f
    let P := fun (J : Finset (Fin n)) (x : BoolCube n) =>
      ∑ S : Finset (Fin n), (if S ⊆ J then c S else 0)*cubeChi n S x
    let seen := fun (J : Finset (Fin n)) (h : BoolCube n → ℝ) =>
      ∀ x y, (∀ i ∈ J, x i = y i) → h x = h y
    (∀ J, seen J (P J) ∧ ∀ h, seen J h → (𝔼 x, P J x*h x) = 𝔼 x, f x*h x) ∧
      (∀ h, seen A h → (𝔼 x, (P B x-P A x)*h x) = 0) ∧
      (𝔼 x, (P B x-P A x)^2) = ∑ S with S ⊆ B ∧ ¬S ⊆ A, (c S)^2 := by
  classical
  intro c P seen
  have coeff J S : boolFourierCoeff n (P J) S = if S⊆J then c S else 0 :=
    boolFourierCoeff_sum_mul_cubeChi _ _
  have test J h (hh : seen J h) S (hs : ¬ S ⊆ J) : boolFourierCoeff n h S = 0 := by
    obtain ⟨i,hi,hj⟩ := not_subset.mp hs
    have eq : (fun x => h (flipCoord x i))=h := by
      funext x; apply hh; intro j hj'; have ne : j ≠ i := fun e => hj (e ▸ hj')
      simp [flipCoord,Function.update_of_ne ne]
    have t := boolFourierCoeff_comp_flipCoord h i S; rw [eq,ite_eq_left hi] at t; linarith
  have cond J h (hh : seen J h) : (𝔼 x,P J x*h x) = 𝔼 x,f x*h x := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul,expect_mul_eq_sum_boolFourierCoeff_mul f h]
    apply sum_congr rfl; intro S _; rw [coeff]; by_cases hs : S⊆J
    · simp [hs,c]
    · simp [hs,test J h hh S hs]
  refine ⟨?_,?_,?_⟩
  · intro J; refine ⟨?_,cond J⟩; intro x y agree
    apply sum_congr rfl; intro S _; by_cases hs : S⊆J
    · congr 1; exact prod_congr rfl fun i hi => congrArg cubeVal (agree i (hs hi))
    · simp [hs]
  · intro h hh; have seenB : seen B h := fun x y agr => hh x y fun i hi => agr i (hab hi)
    simp_rw [sub_mul,expect_sub_distrib,cond B h seenB,cond A h hh,sub_self]
  · rw [expect_sq_eq_sum_boolFourierCoeff_sq,sum_filter]; apply sum_congr rfl; intro S _
    rw [boolFourierCoeff_sub,coeff,coeff]; by_cases sa : S⊆A
    · simp [sa,sa.trans hab]
    · by_cases sb : S⊆B <;> simp [sa,sb]

end BooleanCube
