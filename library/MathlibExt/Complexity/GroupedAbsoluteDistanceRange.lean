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

/-- **Exact iid absolute-distance range from an ordered histogram with known bin means.**
Bin $i$ has mass $p_i$, conditional mean $m_i$ and range $[l_i,h_i]$ of positive
length. The ranges are disjoint except possibly for adjacent endpoints, in increasing
order. Write $B=\sum_{ij}p_ip_j|m_i-m_j|$. Over all finite within-bin laws the
possible expected absolute distances of two independent draws form the closed interval
from $B$ to $B+\sum_i 2p_i^2(m_i-l_i)(h_i-m_i)/(h_i-l_i)$. The lower endpoint needs
no within-bin dispersion; every value in the band is realized with at most two atoms per bin.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about independent-copy differences of sign
scores. The identified interval for iid absolute distance from grouped score data is proved
here. -/
theorem grouped_absolute_distance_range {G : Type*} [Fintype G] [LinearOrder G]
    (p l h m : G → ℝ) (span : ∀ i, l i < h i)
    (mean : ∀ i, m i ∈ Set.Icc (l i) (h i)) (order : ∀ i j, i < j → h i ≤ l j) :
    let K := fun i => 2*(m i-l i)*(h i-m i)/(h i-l i)
    let B := ∑ i,∑ j,p i*p j*|m i-m j|
    let U := ∑ i,p i^2*K i
    let fit := fun {I : Type} [Fintype I] (q x : G → I → ℝ) => ∀ i,
      (∀ k,0≤q i k) ∧ (∑ k,q i k)=1 ∧ (∀ k,x i k∈Set.Icc (l i) (h i)) ∧ (∑ k,q i k*x i k)=m i
    let D := fun {I : Type} [Fintype I] (q x : G → I → ℝ) =>
      ∑ i,∑ j,p i*p j*(∑ k,∑ a,q i k*q j a*|x i k-x j a|)
    (∀ {I : Type} [Fintype I] (q x : G → I → ℝ),fit q x → D q x∈Set.Icc B (B+U)) ∧
      ∀ v∈Set.Icc B (B+U),∃ q x : G → Bool → ℝ,fit q x ∧ D q x=v := by
  classical
  intro K B U fit D
  have width i := sub_pos.mpr (span i)
  have kk i : 0≤K i :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (mean i).1))
      (sub_nonneg.mpr (mean i).2)) (width i).le
  have uu : 0≤U := sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (kk i))
  let within := fun {I : Type} [Fintype I] (q x : G → I → ℝ) i j =>
    ∑ k,∑ a,q i k*q j a*|x i k-x j a|
  have diff {I : Type} [Fintype I] (q x : G → I → ℝ) (f : fit q x) i j :
      (∑ k,∑ a,q i k*q j a*(x i k-x j a))=m i-m j := by
    have term k a : q i k*q j a*(x i k-x j a)=(q i k*x i k)*q j a-q i k*(q j a*x j a) := by ring
    simp_rw [term,sum_sub_distrib,←mul_sum,(f j).2.1,mul_one,(f j).2.2.2,←sum_mul,(f i).2.1,
      one_mul,(f i).2.2.2]
  have decomp {I : Type} [Fintype I] (q x : G → I → ℝ) (f : fit q x) :
      D q x=B+∑ i,p i^2*within q x i i := by
    have cross i j (ne : i≠j) : within q x i j=|m i-m j| := by
      rcases lt_or_gt_of_ne ne with a|b
      · have le k t : x i k≤x j t := ((f i).2.2.1 k).2.trans ((order i j a).trans ((f j).2.2.1 t).1)
        have mm := (mean i).2.trans ((order i j a).trans (mean j).1)
        dsimp only [within]
        simp_rw [abs_of_nonpos (sub_nonpos.mpr (le _ _)),mul_neg,sum_neg_distrib,
          diff q x f,abs_of_nonpos (sub_nonpos.mpr mm)]
      · have le k t : x j t≤x i k := ((f j).2.2.1 t).2.trans ((order j i b).trans ((f i).2.2.1 k).1)
        have mm := (mean j).2.trans ((order j i b).trans (mean i).1)
        dsimp only [within]
        simp_rw [abs_of_nonneg (sub_nonneg.mpr (le _ _)),diff q x f,
          abs_of_nonneg (sub_nonneg.mpr mm)]
    change (∑ i,∑ j,p i*p j*within q x i j)=_; dsimp only [B]; rw [←sum_add_distrib]
    apply sum_congr rfl; intro i _
    have e : (∑ j : G,if i=j then p i^2*within q x i i else 0)=p i^2*within q x i i := by simp
    rw [←e,←sum_add_distrib]; apply sum_congr rfl; intro j _; by_cases same : i=j
    · subst j; simp [sq]
    · rw [ite_eq_right same,cross i j same,add_zero]
  constructor
  · intro I inst q x f; rw [decomp q x f]; have bd i : within q x i i∈Set.Icc 0 (K i) := by
      have qi := (f i).2.1; have mi := (f i).2.2.2
      have lin : (∑ k,q i k*(x i k-l i))=m i-l i := by
        simp_rw [mul_sub,sum_sub_distrib,←sum_mul,qi,one_mul,mi]
      have rin : (∑ k,q i k*(h i-x i k))=h i-m i := by
        simp_rw [mul_sub,sum_sub_distrib,←sum_mul,qi,one_mul,mi]
      have bound k a : (h i-l i)*|x i k-x i a|≤
          (x i k-l i)*(h i-x i a)+(h i-x i k)*(x i a-l i) := by
        rcases le_total (x i k) (x i a) with le|le
        · rw [abs_of_nonpos (sub_nonpos.mpr le)]
          nlinarith only [mul_nonneg (sub_nonneg.mpr ((f i).2.2.1 k).1)
            (sub_nonneg.mpr ((f i).2.2.1 a).2)]
        · rw [abs_of_nonneg (sub_nonneg.mpr le)]
          nlinarith only [mul_nonneg (sub_nonneg.mpr ((f i).2.2.1 a).1)
            (sub_nonneg.mpr ((f i).2.2.1 k).2)]
      refine ⟨sum_nonneg (fun k _ => sum_nonneg (fun a _ =>
        mul_nonneg (mul_nonneg ((f i).1 k) ((f i).1 a)) (abs_nonneg _))),?_⟩
      apply (le_div_iff₀ (width i)).mpr; dsimp only [within]
      simp_rw [sum_mul]
      have cell k a : q i k*q i a*|x i k-x i a| * (h i-l i)≤
          (q i k*(x i k-l i))*(q i a*(h i-x i a))+(q i k*(h i-x i k))*(q i a*(x i a-l i)) := by
        linarith only [mul_le_mul_of_nonneg_left (bound k a) (mul_nonneg ((f i).1 k) ((f i).1 a))]
      apply (sum_le_sum fun k _ => sum_le_sum fun a _ => cell k a).trans_eq
      simp_rw [sum_add_distrib,←mul_sum,lin,rin,←sum_mul,lin,rin]; ring
    constructor
    · exact le_add_of_nonneg_right (sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (bd i).1))
    · exact add_le_add_right
        (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bd i).2 (sq_nonneg _))) _
  · intro v hv
    obtain ⟨t,ht,eq⟩ : ∃ t∈Set.Icc (0:ℝ) 1,B+t*U=v := by
      by_cases zero : U=0
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [hv.1,hv.2,zero]⟩
      · have pu := uu.lt_of_ne (Ne.symm zero)
        exact ⟨(v-B)/U,⟨div_nonneg (sub_nonneg.mpr hv.1) uu,
          (div_le_one pu).mpr (by linarith only [hv.2])⟩,by field_simp; ring⟩
    let q := fun i (b : Bool) => if b then (m i-l i)/(h i-l i) else (h i-m i)/(h i-l i)
    let x := fun i (b : Bool) => (1-t)*m i+t*(if b then h i else l i)
    have weights i : 0≤q i true ∧ 0≤q i false :=
      ⟨div_nonneg (sub_nonneg.mpr (mean i).1) (width i).le,
      div_nonneg (sub_nonneg.mpr (mean i).2) (width i).le⟩
    have endpoints i (b : Bool) : x i b∈Set.Icc (l i) (h i) := by
      have a := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (mean i).1)
      have c := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (mean i).2)
      have v := mul_nonneg ht.1 (width i).le
      cases b <;> dsimp [x] <;> constructor <;> linarith only [a,c,v]
    have good : fit q x := by
      intro i; refine ⟨fun b => ?_,?_,endpoints i,?_⟩
      · cases b
        · exact (weights i).2
        · exact (weights i).1
      · simp [q]; field_simp [(width i).ne']; ring
      · simp [q,x]; field_simp [(width i).ne']; ring
    have dist i : within q x i i=t*K i := by
      have e : x i true-x i false=t*(h i-l i) := by dsimp [x]; ring
      have v := mul_nonneg ht.1 (width i).le; dsimp only [within]; simp only [Fintype.sum_bool,
        sub_self,abs_zero,mul_zero,zero_add,add_zero,abs_sub_comm (x i false) (x i true),
        e,abs_of_nonneg v]
      dsimp [K,q]; field_simp [(width i).ne']; ring
    refine ⟨q,x,good,?_⟩; rw [decomp _ _ good]
    simp_rw [dist,mul_left_comm (p _^2) t,←mul_sum]; exact eq

end MathlibExt.Probability
