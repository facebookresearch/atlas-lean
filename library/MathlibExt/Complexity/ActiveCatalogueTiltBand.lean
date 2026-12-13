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
open Finset Set
open scoped BigOperators

/-- **An unrecorded anchor tilt has a sharp open ray of fits after all ties are discarded.**
Each catalogue has one anchor and at least two background labels, all with positive mass. Draw
independently, one label per catalogue. Skip matches. Keep the anchor's named partner, dividing
these frequencies by the observed frequency of distinct background pairs. Multiply the anchor
odds in just the first catalogue by the same `r>1` at each step. Two settings leave an entire
feasible ray. Each point fixes both background laws and absolute anchor odds. A third setting
identifies the multiplier; the other two background names need not have distinct source-mass
ratios.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, compares labels from independent draws. The
one-catalogue tilt experiment after match erasure is proved here. -/
theorem active_catalogue_tilt_band {I : Type*} [Fintype I] [Nontrivial I] (y d : I → ℝ)
    (py : ∀ i, 0 < y i) (pd : ∀ i, 0 < d i) :
    let Y := ∑ i,y i; let D := ∑ i,d i
    let B := fun (p q : I → ℝ) => 1-∑ i,p i*q i
    let fit := fun (r a b : ℝ) (p q : I → ℝ) => 1<r ∧ 0<a ∧ 0<b ∧
      (∀ i,0<p i ∧ 0<q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ 0<B p q ∧
      ∀ i,(a*q i+b*p i)/(B p q)=y i ∧ (a*r*q i+b*p i)/(B p q)=y i+d i
    (∀ r : ℝ,(∃ a b p q,fit r a b p q) ↔ ∀ i,1+d i/y i<r) ∧
      ∀ r a b p q,fit r a b p q →
        (∀ i,q i=d i/D ∧ p i=(y i-d i/(r-1))/(Y-D/(r-1))) ∧
          a=B p q*D/(r-1) ∧ b=B p q*(Y-D/(r-1)) ∧
            ∀ e : I → ℝ,(∀ i,(a*r^2*q i+b*p i)/(B p q)=y i+d i+e i) ↔ ∀ i,e i=r*d i := by
  classical
  intro Y D B fit
  have dy : 0<D := sum_pos (fun i _ => pd i) univ_nonempty
  have dec r a b p q (ok : fit r a b p q) :
      let u := a/B p q; let v := b/B p q
      (∀ i,(r-1)*u*q i=d i ∧ v*p i=y i-d i/(r-1)) ∧ (r-1)*u=D ∧ v=Y-D/(r-1) := by
    intro u v; obtain ⟨pr,_,_,_,np,nq,bb,all⟩ := ok; have rr := sub_pos.mpr pr
    have h i : (r-1)*u*q i=d i ∧ v*p i=y i-d i/(r-1) := by
      have l := (div_eq_iff bb.ne').mp (all i).1; have t := (div_eq_iff bb.ne').mp (all i).2
      have au : u*(B p q)=a := div_mul_cancel₀ _ bb.ne'
      have bv : v*(B p q)=b := div_mul_cancel₀ _ bb.ne'
      have e : (r-1)*u*q i=d i := by
        apply mul_right_cancel₀ bb.ne'; linear_combination t-l+(r-1)*q i*au
      have first : u*q i+v*p i=y i := by
        apply mul_right_cancel₀ bb.ne'; linear_combination l+q i*au+p i*bv
      have part : u*q i=d i/(r-1) := (eq_div_iff rr.ne').mpr (by linear_combination e)
      rw [part] at first; exact ⟨e,by linarith only [first]⟩
    refine ⟨h,?_,?_⟩
    · change _=∑ i,d i; simp_rw [←(h _).1,←mul_sum,nq,mul_one]
    · have e := sum_congr (s₁ := (univ : Finset I)) rfl fun i _ => (h i).2
      rw [←mul_sum,np,mul_one,sum_sub_distrib,←sum_div] at e; exact e
  refine ⟨?_,?_⟩
  · intro r; constructor
    · rintro ⟨a,b,p,q,ok⟩ i; have m := (dec _ _ _ _ _ ok).1 i
      have v := div_pos ok.2.2.1 ok.2.2.2.2.2.2.1
      have less := mul_pos v (ok.2.2.2.1 i).1; rw [m.2] at less
      have e := (div_lt_iff₀ (sub_pos.mpr ok.1)).mp (sub_pos.mp less)
      have d := (div_lt_iff₀ (py i)).mpr (show d i<(r-1)*y i by linarith only [e])
      linarith only [d]
    · intro good; let i := Classical.choice (inferInstance : Nonempty I)
      have pr : 1<r := by linarith only [good i,div_pos (pd i) (py i)]
      let u := D/(r-1); let f := fun i => y i-d i/(r-1); let v := ∑ i,f i
      have rr := sub_pos.mpr pr; have pu : 0<u := div_pos dy rr
      have pf i : 0<f i := by
        apply sub_pos.mpr; apply (div_lt_iff₀ rr).mpr
        have e := (div_lt_iff₀ (py i)).mp (show d i/y i<r-1 by linarith only [good i])
        linarith only [e]
      have pv : 0<v := sum_pos (fun i _ => pf i) univ_nonempty
      let p := fun i => f i/v; let q := fun i => d i/D
      have np : ∑ i,p i=1 := by dsimp only [p]; rw [←sum_div]; exact div_self pv.ne'
      have nq : ∑ i,q i=1 := by dsimp only [q]; rw [←sum_div]; exact div_self dy.ne'
      have pp i := div_pos (pf i) pv; have pq i := div_pos (pd i) dy
      have cap i : q i<1 := by
        obtain ⟨j,ne⟩ := exists_ne i; have l := single_le_sum (s := univ.erase i)
          (fun k _ => (pq k).le) (mem_erase.mpr ⟨ne,mem_univ _⟩)
        have e := sum_erase_add (univ : Finset I) q (mem_univ i); rw [nq] at e
        linarith only [e,l,pq j]
      have bb : 0<B p q := sub_pos.mpr (np ▸ sum_lt_sum_of_nonempty univ_nonempty
        (fun i _ => mul_lt_of_lt_one_right (pp i) (cap i)))
      refine ⟨u*(B p q),v*(B p q),p,q,pr,mul_pos pu bb,mul_pos pv bb,fun i => ⟨pp i,pq i⟩,np,nq,
        bb,?_⟩
      intro j; have base : u*q j+v*p j=y j := by
        dsimp only [u,q,p,f]; field_simp [rr.ne',dy.ne',pv.ne']; ring
      have step : (r-1)*u*q j=d j := by dsimp only [u,q]; field_simp
      constructor <;> apply (div_eq_iff bb.ne').mpr
      · linear_combination (B p q)*base
      · linear_combination (B p q)*(base+step)
  · intro r a b p q ok; obtain ⟨h,one,two⟩ := dec _ _ _ _ _ ok
    have rr := sub_pos.mpr ok.1; have bb := ok.2.2.2.2.2.2.1
    have pv := div_pos ok.2.2.1 bb
    have bv := (div_eq_iff bb.ne').mp two
    refine ⟨?_,?_,by linarith only [bv],?_⟩
    · intro i; constructor
      · apply (eq_div_iff dy.ne').mpr; rw [←one]; linear_combination (h i).1
      · apply (eq_div_iff (two ▸ pv.ne')).mpr; rw [←two]; linear_combination (h i).2
    · apply (eq_div_iff rr.ne').mpr; have e := congrArg (·*(B p q)) one; field_simp [bb.ne'] at e
      linarith only [e]
    · intro e; have next i : (a*r^2*q i+b*p i)/(B p q)=y i+d i+r*d i := by
        have l := (div_eq_iff bb.ne').mp (ok.2.2.2.2.2.2.2 i).1
        have t := (div_eq_iff bb.ne').mp (ok.2.2.2.2.2.2.2 i).2
        apply (div_eq_iff bb.ne').mpr; linear_combination (1+r)*t-r*l
      simp_rw [next]; constructor <;> intro all i <;> linarith only [all i]

end MathlibExt.Probability
