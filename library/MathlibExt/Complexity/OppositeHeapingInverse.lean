/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Opposite rounding reports identify the underlying mass and both local error flows.**
Index adjacent even and odd bins by $j\ge0$. One instrument may round an odd report
down by one; the other may round it up by one. Neither moves even values. Given the
two observed nonnegative tables $(l_e,l_o)$ and $(r_e,r_o)$, let $P_j$ be their total
mass difference on completed pairs before $j$, and $D_j=P_j+l_e(j)-r_e(j)$.
A nonnegative explanation exists exactly if $0\le P_j\le r_e(j)$ and $0\le D_j$
everywhere. The true even and odd masses and both moved amounts are unique, including
at empty odd bins. Probability tables and finite histograms may be padded with zeros.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The exact
compatibility and recovery conditions for opposite rounding of odd bins are proved here. -/
theorem opposite_heaping_inverse (le lo re ro : ℕ → ℝ) (pl : ∀ j, 0 ≤ lo j)
    (pr : ∀ j, 0 ≤ ro j) :
    let P := fun j => ∑ k∈range j,(le k+lo k-re k-ro k)
    let D := fun j => P j+le j-re j
    let fit := fun (y x d v : ℕ → ℝ) => v 0=0 ∧ ∀ j,
      0≤y j ∧ 0≤d j ∧ 0≤v (j+1) ∧ d j≤x j ∧ v (j+1)≤x j ∧
      le j=y j+d j ∧ re j=y j+v j ∧ lo j=x j-d j ∧ ro j=x j-v (j+1)
    let good := ∀ j,0≤P j ∧ P j≤re j ∧ 0≤D j
    ((∃ y x d v,fit y x d v) ↔ good) ∧
      (good → fit (fun j => re j-P j) (fun j => lo j+D j) D P) ∧
      ∀ y x d v,fit y x d v → ∀ j,v j=P j ∧ d j=D j ∧ y j=re j-P j ∧ x j=lo j+D j := by
  intro P D fit good
  have p0 : P 0=0 := by simp [P]
  have step j : P (j+1)=P j+le j+lo j-re j-ro j := by dsimp only [P]; rw [sum_range_succ]; ring
  have calcFit y x d v (h : fit y x d v) :
      ∀ j,v j=P j ∧ d j=D j ∧ y j=re j-P j ∧ x j=lo j+D j := by
    have inv j : v j=P j := by
      induction j with
      | zero => exact h.1.trans p0.symm
      | succ j ih => obtain ⟨_,_,_,_,_,a,b,c,e⟩ := h.2 j; rw [step]; linarith only [a,b,c,e,ih]
    intro j; obtain ⟨_,_,_,_,_,a,b,c,_⟩ := h.2 j
    dsimp only [D]; exact ⟨inv j,by linarith only [a,b,inv j],by linarith only [b,inv j],
      by linarith only [a,b,c,inv j]⟩
  have build (g : good) : fit (fun j => re j-P j) (fun j => lo j+D j) D P := by
    refine ⟨p0,fun j => ?_⟩; obtain ⟨_,yr,dr⟩ := g j
    refine ⟨sub_nonneg.mpr yr,dr,(g _).1,by linarith only [pl j],?_,?_,by ring,by ring,?_⟩
    · dsimp only [D]; linarith only [step j,pr j]
    · dsimp only [D]; ring
    · dsimp only [D]; linarith only [step j]
  refine ⟨⟨fun ⟨y,x,d,v,h⟩ j => ?_,fun g => ⟨_,_,_,_,build g⟩⟩,build,calcFit⟩
  have eq := calcFit _ _ _ _ h j; have f := h.2 j
  have pv : 0≤v j := by cases j with | zero => rw [h.1] | succ j => exact (h.2 j).2.2.1
  exact ⟨eq.1 ▸ pv,by linarith only [eq.2.2.1,f.1],eq.2.1 ▸ f.2.1⟩

end MathlibExt.Probability
