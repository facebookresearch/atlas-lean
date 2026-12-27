/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Minimum chi-square calibration to a higher mean truncates an affine density at zero.**
Give a finite score table strictly positive reference masses totaling one. For a target
mean $m$ strictly above its reference mean but below the largest score, exactly one positive
slope $t$ makes the weights proportional to $p_i\max(0,1+t(z_i-m))$ have mean $m$. This
law uniquely minimizes the sum of squared masses over reference masses (one plus chi-square
divergence). Every feasible competitor pays its squared weighted distance to that law plus
a nonnegative penalty for mass placed where the affine density is negative.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, expresses reweighted finite averages by density
multiplication. The minimum chi-square calibration and clipping gap are proved here. -/
theorem capped_affine_mean_reweighting {I : Type*} [Fintype I] (z p : I → ℝ) (m : ℝ)
    (pp : ∀ i, 0 < p i) (unit : ∑ i, p i = 1) (rise : (∑ i, p i * z i) < m) (above : ∃ i, m < z i) :
    let d := fun i => z i-m
    let h := fun t i => max 0 (1+t*d i); let Z := fun t => ∑ i,p i*h t i
    let a := fun t i => p i*h t i/Z t
    let fit := fun (q : I → ℝ) => (∀ i,0≤q i) ∧ (∑ i,q i)=1 ∧ (∑ i,q i*z i)=m
    let cost := fun (q : I → ℝ) => ∑ i,(q i)^2/p i
    ∃ t : ℝ,0<t ∧ fit (a t) ∧ (∀ s : ℝ,0≤s → fit (a s) → s=t) ∧ ∀ q,fit q →
      cost q=cost (a t)+(∑ i,(q i-a t i)^2/p i)+2/Z t*∑ i,q i*max 0 (-(1+t*d i)) ∧
      cost (a t)≤cost q ∧ (cost (a t)=cost q ↔ q=a t) := by
  classical
  intro d h Z a fit cost
  obtain ⟨k,hk⟩ := above; have dk : 0<d k := sub_pos.mpr hk
  let F := fun t => ∑ i,p i*h t i*d i
  have zpos t (pt : 0≤t) : 0<Z t := by
    refine sum_pos' (fun i _ => mul_nonneg (pp i).le (le_max_left ..)) ⟨k,mem_univ _,?_⟩
    exact mul_pos (pp k) (lt_of_lt_of_le (by nlinarith only [mul_nonneg pt dk.le] : 0<1+t*d k)
      (le_max_right ..))
  have mono s t (ps : 0≤s) (lt : s<t) i : p i*h s i*d i≤p i*h t i*d i := by
    dsimp only [h]; by_cases pos : 0≤d i
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (max_le_max_left _ (by linarith only [mul_le_mul_of_nonneg_right lt.le pos])) (pp i).le) pos
    · apply mul_le_mul_of_nonpos_right _ (le_of_not_ge pos)
      apply mul_le_mul_of_nonneg_left _ (pp i).le
      apply max_le_max_left; linarith only [mul_le_mul_of_nonpos_right lt.le (le_of_not_ge pos)]
  have inc s t (ps : 0≤s) (lt : s<t) : F s<F t := by
    apply sum_lt_sum (fun i _ => mono s t ps lt i); refine ⟨k,mem_univ _,?_⟩
    dsimp only [h]; rw [max_eq_right (by nlinarith only [mul_nonneg ps dk.le]),
      max_eq_right (by nlinarith only [mul_nonneg (ps.trans lt.le) dk.le])]
    nlinarith only [mul_pos (pp k) (mul_pos (sub_pos.mpr lt) (sq_pos_of_pos dk))]
  have base : F 0=(∑ i,p i*z i)-m := by
    dsimp only [F,h]; simp only [zero_mul,add_zero,max_eq_right zero_le_one,mul_one]
    dsimp only [d]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,unit,one_mul]
  let v := (m-(∑ i,p i*z i))/(p k*(d k)^2)+1
  have vp : 0<v := add_pos (div_pos (sub_pos.mpr rise) (mul_pos (pp _) (sq_pos_of_pos dk)))
    zero_lt_one
  have peak : 0≤F v := by
    have diff i := sub_nonneg.mpr (mono 0 v le_rfl vp i)
    have le := single_le_sum (fun i (_ : i∈univ) => diff i) (mem_univ k)
    rw [sum_sub_distrib] at le; change _≤F v-F 0 at le; rw [base] at le
    dsimp only [h] at le
    rw [max_eq_right (by nlinarith only [mul_nonneg vp.le dk.le] : 0≤1+v*d k)] at le
    have val : (v-1)*(p k*(d k)^2)=m-∑ i,p i*z i := by
      dsimp only [v]; rw [add_sub_cancel_right,
        div_mul_cancel₀ _ (mul_pos (pp k) (sq_pos_of_pos dk)).ne']
    simp only [zero_mul,add_zero,max_eq_right zero_le_one,mul_one] at le
    nlinarith only [le,val,mul_pos (pp k) (sq_pos_of_pos dk)]
  have cont : Continuous F := by dsimp only [F,h]; fun_prop
  obtain ⟨t,ht,root⟩ := intermediate_value_Icc vp.le cont.continuousOn
    (show (0:ℝ)∈Set.Icc (F 0) (F v) from ⟨base.trans_le (sub_nonpos.mpr rise.le),peak⟩)
  have pt : 0<t := lt_of_le_of_ne ht.1 (fun eq => (sub_neg.mpr rise).ne (base ▸ (eq ▸ root)))
  have norm s (hs : 0≤s) : (∑ i,a s i)=1 := by
    dsimp only [a]; rw [←sum_div,div_self (zpos s hs).ne']
  have avg s : (∑ i,a s i*d i)=F s/Z s := by
    dsimp only [F,a]; simp only [div_mul_eq_mul_div,sum_div]
  have centered (q : I → ℝ) (mass : (∑ i,q i)=1) : (∑ i,q i*d i)=(∑ i,q i*z i)-m := by
    dsimp only [d]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul]
  have atMean : (∑ i,a t i*z i)=m := by
    have e := avg t; rw [centered _ (norm t ht.1),root,zero_div] at e; exact sub_eq_zero.mp e
  refine ⟨t,pt,⟨fun i => div_nonneg (mul_nonneg (pp i).le (le_max_left ..)) (zpos t ht.1).le,
    norm t ht.1,atMean⟩,?_,?_⟩
  · rintro s hs ⟨_,mass,mean⟩; have e := avg s; rw [centered _ mass,mean,sub_self] at e
    have zs := (div_eq_zero_iff.mp e.symm).resolve_right (zpos s hs).ne'
    rcases lt_trichotomy s t with lt|eq|gt
    · exact False.elim ((inc s t hs lt).ne (zs.trans root.symm))
    · exact eq
    · exact False.elim ((inc t s ht.1 gt).ne (root.trans zs.symm))
  · rintro q ⟨pq,mass,mean⟩; let clip := fun i => max 0 (-(1+t*d i))
    have qt := centered q mass; rw [mean,sub_self] at qt
    have at0 := centered _ (norm t ht.1); rw [atMean,sub_self] at at0
    have ortho : (∑ i,(q i-a t i)*(1+t*d i))=0 := by
      have step i : (q i-a t i)*(1+t*d i)=(q i-a t i)+t*(q i*d i-a t i*d i) := by ring
      simp_rw [step,sum_add_distrib,←mul_sum,sum_sub_distrib]; rw [qt,at0,mass,norm t ht.1]; ring
    have cell i : (q i)^2/p i=(a t i)^2/p i+(q i-a t i)^2/p i+
        2/Z t*((q i-a t i)*(1+t*d i))+2/Z t*(q i*clip i) := by
      dsimp only [a,h,clip]; rcases le_total 0 (1+t*d i) with le|le
      · rw [max_eq_right le,max_eq_left (neg_nonpos.mpr le)]
        field_simp [(pp i).ne',(zpos t ht.1).ne']; ring
      · rw [max_eq_left le,max_eq_right (neg_nonneg.mpr le)]; ring
    have gap : cost q=cost (a t)+(∑ i,(q i-a t i)^2/p i)+2/Z t*∑ i,q i*clip i := by
      dsimp only [cost]; conv_lhs => arg 2; ext i; rw [cell i]
      simp_rw [sum_add_distrib,←mul_sum,ortho,mul_zero,add_zero]
    have nn i := div_nonneg (sq_nonneg (q i-a t i)) (pp i).le
    have pen := mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) (zpos t ht.1).le)
      (sum_nonneg (s := univ) (fun i _ => mul_nonneg (pq i)
        (le_max_left 0 (-(1+t*d i)))))
    have total := sum_nonneg (s := univ) (fun i _ => nn i)
    refine ⟨gap,by linarith only [gap,total,pen],⟨?_,fun e => e ▸ rfl⟩⟩
    · intro eq; have zero : (∑ i,(q i-a t i)^2/p i)=0 := by linarith only [gap,total,pen,eq]
      funext i; have h := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp zero i (mem_univ _)
      have e := (div_eq_zero_iff.mp h).resolve_right (pp i).ne'; nlinarith only [e]

end MathlibExt.Probability
