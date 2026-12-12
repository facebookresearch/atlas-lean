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

/-- **Unanimous pair and triple histograms identify unequal urn multiplicities.**
From each without-replacement sample retain its common label only when all draws agree.
The two- and three-draw retained histograms have respective weights $(n_i)_2,(n_i)_3$.
If every count exceeds two, these two separately normalized readings identify every
multiplicity unless all counts are equal. In the equal case every common count above
two has the same readings. Absolute rates of unanimous draws are not supplied.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks for the collision probability of two
independent draws from a cube density. Recovery of finite multiplicities from separately
normalized unanimous draws without replacement is proved here. -/
theorem unanimous_urn_size_inverse {I : Type*} [Fintype I] [Nonempty I] (n m : I → ℝ)
    (hn : ∀ i, 2 < n i) (hm : ∀ i, 2 < m i) :
    let A := fun (s : I → ℝ) i => s i*(s i-1)
    let B := fun s i => A s i*(s i-2)
    let hist := fun (f : I → ℝ) i => f i/(∑ j,f j)
    (hist (A n)=hist (A m) ∧ hist (B n)=hist (B m)) ↔
      n=m ∨ ((∀ i j,n i=n j) ∧ (∀ i j,m i=m j)) := by
  classical
  intro A B hist
  have pos (s : I → ℝ) (h : ∀ i,2<s i) i : 0<A s i ∧ 0<B s i := by
    have p : 0<s i*(s i-1) := mul_pos (by linarith only [h i]) (by linarith only [h i])
    exact ⟨p,mul_pos p (by linarith only [h i])⟩
  have coeff (f g : I → ℝ) (pf : ∀ i,0<f i) (pg : ∀ i,0<g i) (eq : hist f=hist g) :
      ∃ c>0,∀ i,g i=c*f i := by
    have sf := sum_pos (fun i _ => pf i) univ_nonempty
    have sg := sum_pos (fun i _ => pg i) univ_nonempty
    refine ⟨(∑ i,g i)/(∑ i,f i),div_pos sg sf,fun i => ?_⟩; have e := congrFun eq i
    dsimp only [hist] at e; field_simp [sf.ne',sg.ne'] at e ⊢; linarith only [e]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨c,pc,ec⟩ := coeff _ _ (fun i => (pos n hn i).1) (fun i => (pos m hm i).1) a
    obtain ⟨d,pd,ed⟩ := coeff _ _ (fun i => (pos n hn i).2) (fun i => (pos m hm i).2) b
    let r := d/c; have pr : 0<r := div_pos pd pc
    have shift i : m i=r*(n i-2)+2 := by
      have e := ed i; dsimp only [B] at e; rw [ec] at e
      dsimp only [r]; field_simp [pc.ne']; apply mul_left_cancel₀ (pos n hn i).1.ne'
      linear_combination e
    by_cases flat : ∀ i j,n i=n j
    · right; exact ⟨flat,fun i j => by rw [shift i,shift j,flat i j]⟩
    · left; push Not at flat; obtain ⟨i,j,nij⟩ := flat
      let x := n i-2; let y := n j-2
      have px : 0<x := sub_pos.mpr (hn i); have py : 0<y := sub_pos.mpr (hn j)
      have h1 := ec i; have h2 := ec j; dsimp only [A] at h1 h2; rw [shift] at h1 h2
      have e1 : (r*x+2)*(r*x+1)=c*((x+2)*(x+1)) := by dsimp only [x]; linarith only [h1]
      have e2 : (r*y+2)*(r*y+1)=c*((y+2)*(y+1)) := by dsimp only [y]; linarith only [h2]
      have fac : (r-1)*(x-y)*(3*r*x*y+2*(r+1)*(x+y)+6)=0 := by
        linear_combination ((y+2)*(y+1))*e1-((x+2)*(x+1))*e2
      have ne : x-y≠0 := sub_ne_zero.mpr (by
        dsimp only [x,y]; intro eq; exact nij (by linarith only [eq]))
      have cp : 0<3*r*x*y+2*(r+1)*(x+y)+6 := by positivity
      have first := (mul_eq_zero.mp fac).resolve_right cp.ne'
      have rr := sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_right ne)
      funext k; rw [shift,rr]; ring
  · rintro (rfl|⟨nf,mf⟩); · exact ⟨rfl,rfl⟩
    let k := Classical.arbitrary I
    have af (s : I → ℝ) (flat : ∀ i j,s i=s j) : A s=fun _ => A s k := funext fun i => by
      dsimp only [A]; rw [flat i k]
    have bf (s : I → ℝ) (flat : ∀ i j,s i=s j) : B s=fun _ => B s k := funext fun i => by
      dsimp only [A,B]; rw [flat i k]
    have constant (v : ℝ) (pv : 0<v) : hist (fun _ => v)=fun _ => (Fintype.card I:ℝ)⁻¹ := by
      funext i; dsimp only [hist]; simp only [sum_const,card_univ,nsmul_eq_mul]; field_simp
    constructor
    · rw [af n nf,af m mf,constant _ (pos n hn k).1,constant _ (pos m hm k).1]
    · rw [bf n nf,bf m mf,constant _ (pos n hn k).2,constant _ (pos m hm k).2]

end MathlibExt.Probability
