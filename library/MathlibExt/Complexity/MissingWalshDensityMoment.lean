/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Set
open scoped BigOperators

/-- **One unspecified nonconstant Walsh moment has an exact feasible interval.**
Specify every coefficient except the one at a nonempty set $T$, with constant coefficient
one. Let $P$ be the inverse transform of the specified coefficients alone. If $u,v$ are
the minimum values of $P$ where $\chi_T$ is $+1,-1$ respectively, a nonnegative mean-one
table with missing coefficient $t$ exists exactly for $-u\le t\le v$. Each feasible $t$
gives one table, namely $P+t\chi_T$; an empty interval means no completion exists.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, defines cube densities, and Proposition 1.8, p.
25, gives the Walsh coefficient formula. The exact interval of feasible values for one missing
nonconstant coefficient, and uniqueness of the density once it is chosen, are proved here. -/
theorem missing_walsh_density_moment {n : ℕ} (T : Finset (Fin n)) (ne : T.Nonempty)
    (c : Finset (Fin n) → ℝ) (c0 : c ∅ = 1) :
    let P := fun x => ∑ S : Finset (Fin n), (if S=T then 0 else c S)*cubeChi n S x
    let ok := fun (g : BoolCube n → ℝ) (t : ℝ) => (∀ x,0 ≤ g x) ∧ (𝔼 x,g x)=1 ∧
      boolFourierCoeff n g T=t ∧ ∀ S,S≠T → boolFourierCoeff n g S=c S
    ∃ a b : BoolCube n,cubeChi n T a=1 ∧ cubeChi n T b= -1 ∧
      (∀ x,cubeChi n T x=1 → P a ≤ P x) ∧ (∀ x,cubeChi n T x= -1 → P b ≤ P x) ∧
      ∀ t, ((∃ g,ok g t) ↔ t∈Icc (-P a) (P b)) ∧
        (t∈Icc (-P a) (P b) → ∃! g,ok g t) ∧ ∀ g,ok g t → ∀ x,g x=P x+t*cubeChi n T x := by
  classical
  intro P ok
  let e : BoolCube n := fun _ => true
  have atE : cubeChi n T e=1 := by simp [cubeChi,e]
  obtain ⟨j,hj⟩ := ne
  have atF : cubeChi n T (flipCoord e j)= -1 := by rw [cubeChi_flipCoord,ite_eq_left hj,atE]
  let A := univ.filter fun x : BoolCube n => cubeChi n T x=1
  let B := univ.filter fun x : BoolCube n => cubeChi n T x= -1
  obtain ⟨a,ah,low⟩ := exists_min_image A P
    (show A.Nonempty from ⟨e,mem_filter.mpr ⟨mem_univ _,atE⟩⟩)
  obtain ⟨b,bh,high⟩ := exists_min_image B P
    (show B.Nonempty from ⟨_,mem_filter.mpr ⟨mem_univ _,atF⟩⟩)
  have ap := (mem_filter.mp ah).2; have bm := (mem_filter.mp bh).2
  let G := fun t (x : BoolCube n) => P x+t*cubeChi n T x
  have coeff t S : boolFourierCoeff n (G t) S=if S=T then t else c S := by
    dsimp only [G,P]; rw [boolFourierCoeff_add,boolFourierCoeff_sum_mul_cubeChi,
      boolFourierCoeff_const_mul,boolFourierCoeff_cubeChi]; by_cases eq : S=T <;> simp [eq,Ne.symm]
  have recon g t (h : ok g t) : g=G t := by
    apply boolFourierCoeff_injective; funext S; rw [coeff]; by_cases eq : S=T
    · subst S; simp [h.2.2.1]
    · rw [ite_eq_right eq,h.2.2.2 S eq]
  have nn t : (∀ x,0 ≤ G t x) ↔ t∈Icc (-P a) (P b) := by
    constructor
    · intro all; have a0 := all a; have b0 := all b; dsimp only [G] at a0 b0
      rw [ap,mul_one] at a0; rw [bm,mul_neg_one] at b0; constructor <;> linarith
    · rintro ⟨l,r⟩ x; dsimp only [G]; rcases cubeChi_eq_one_or_neg_one T x with s|s
      · rw [s,mul_one]; linarith only [l,low x (mem_filter.mpr ⟨mem_univ _,s⟩)]
      · rw [s,mul_neg_one]; linarith only [r,high x (mem_filter.mpr ⟨mem_univ _,s⟩)]
  have valid t (ht : t∈Icc (-P a) (P b)) : ok (G t) t := by
    refine ⟨(nn t).mpr ht,?_,by simp [coeff],fun S eq => by simp [coeff,eq]⟩
    rw [expect_eq_boolFourierCoeff_empty,coeff,
      ite_eq_right (Ne.symm (Finset.nonempty_iff_ne_empty.mp ⟨j,hj⟩)),c0]
  refine ⟨a,b,ap,bm,fun x h => low _ (mem_filter.mpr ⟨mem_univ _,h⟩),
    fun x h => high _ (mem_filter.mpr ⟨mem_univ _,h⟩),?_⟩
  intro t; refine ⟨⟨?_,fun h => ⟨G t,valid t h⟩⟩,
    fun h => ⟨G t,valid t h,fun g hg => recon g t hg⟩,
    fun g hg x => congrFun (recon g t hg) x⟩
  rintro ⟨g,hg⟩; exact (nn t).mp ((recon g t hg) ▸ hg.1)

end BooleanCube
