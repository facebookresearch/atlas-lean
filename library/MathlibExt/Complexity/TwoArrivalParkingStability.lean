/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem twoTerms {I : Type*} [Fintype I] (v : I → ℝ)
    (pos : ∀ i, 0 ≤ v i) {i j : I} (ne : i ≠ j) : v i + v j ≤ ∑ l, v l := by
  classical
  rw [←sum_pair ne]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => pos l

/-- **Almost equal occupied-stall readings force disputed home laws toward two stalls.**
Two independent arrivals choose home stalls from one probability law on a finite nonempty
set. Both occupy their homes unless these coincide, when the second uses a fallback stall.
The fallback probabilities are nonnegative and sum to one in each row; in the arrival model
they never select the same stall, but the bound below does not need this. Only the marginal
chance that each stall is occupied is measured. If two home
laws have total variation $t$, some set of at most two stalls leaves combined home mass
outside it of at most the sum of the absolute reading errors divided by $t$, when $t>0$.
In particular, identical readings for distinct home laws force both laws to be supported
on at most two stalls. On a directed three-stall cycle, moving mass $a$ from a point law
to its next stall changes the sum of the absolute reading errors by only $2a^2$, for every
$0\le a\le1$. Thus a uniform linear inverse estimate fails even on that fixed cycle.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite-coordinate sampling.
The fallback stability and the quadratic reading loss are proved here. -/
theorem two_arrival_parking_stability :
    (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (K : I → I → ℝ) (p q : I → ℝ),
      (∀ i j,0≤K i j) → (∀ i,(∑ j,K i j)=1) →
      (∀ i,0≤p i ∧ 0≤q i) → (∑ i,p i)=1 → (∑ i,q i)=1 →
      let occ := fun (w : I → ℝ) i => 2*w i-w i^2+∑ j,K j i*w j^2
      let t := (∑ i,|p i-q i|)/2; let err := ∑ i,|occ p i-occ q i|
      ∃ a b : I,let outside := univ.filter fun i => i≠a ∧ i≠b
        t*(∑ i∈outside,(p i+q i))≤err ∧
          (0<t → err=0 → ∀ i∈outside,p i=0 ∧ q i=0)) ∧
      (∀ a ∈ Set.Icc (0:ℝ) 1,let p : Fin 3 → ℝ := ![1,0,0]; let q : Fin 3 → ℝ := ![1-a,a,0]
        let occ := fun (w : Fin 3 → ℝ) i => 2*w i-w i^2+w (i+2)^2
        (∑ i,|p i-q i|)=2*a ∧ (∑ i,|occ p i-occ q i|)=2*a^2) := by
  constructor
  · intro I _ _ _ K p q kn km nn pm qm occ t err
    let d := fun i => p i-q i; let s := fun i => p i+q i
    let up := fun i => max (d i) 0; let dn := fun i => max (-d i) 0
    have split i : up i-dn i=d i ∧ up i+dn i=|d i| := by
      dsimp only [up,dn]; by_cases e : 0≤d i
      · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),abs_of_nonneg e]; simp
      · have h := le_of_not_ge e; rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
        simp
    have pn i : 0≤up i := le_max_right _ _
    have qn i : 0≤dn i := le_max_right _ _
    have dt : (∑ i,up i)=∑ i,dn i := by
      apply sub_eq_zero.mp; rw [←sum_sub_distrib]; simp_rw [(split _).1]
      dsimp only [d]; rw [sum_sub_distrib,pm,qm]; ring
    have norm : (∑ i,up i)=t ∧ (∑ i,dn i)=t := by
      have z : (∑ i,up i)+(∑ i,dn i)=2*t := by
        rw [←sum_add_distrib]; simp_rw [(split _).2]; dsimp only [t,d]; ring
      exact ⟨by linarith,by linarith⟩
    obtain ⟨a,_,A⟩ := exists_max_image univ up univ_nonempty
    obtain ⟨b,_,B⟩ := exists_max_image univ dn univ_nonempty
    refine ⟨a,b,?_⟩; intro out
    have ub i : |d i|≤t := by
      by_cases h : 0≤d i
      · rw [abs_of_nonneg h,←norm.1]; have r : d i=up i := (max_eq_left h).symm
        rw [r]; exact single_le_sum (fun j _ => pn j) (mem_univ i)
      · have l := le_of_not_ge h; rw [abs_of_nonpos l,←norm.2]
        have r : -d i=dn i := (max_eq_left (neg_nonneg.mpr l)).symm
        rw [r]; exact single_le_sum (fun j _ => qn j) (mem_univ i)
    have half i (hi : i∈out) : 2*|d i|≤t := by
      have off : i≠a ∧ i≠b := (mem_filter.mp hi).2
      by_cases h : 0≤d i
      · have hi := twoTerms up pn off.1; rw [norm.1] at hi
        have u : up i=d i := max_eq_left h
        rw [abs_of_nonneg h]; linarith only [hi,u,A i (mem_univ i)]
      · have l := le_of_not_ge h; have hi := twoTerms dn qn off.2; rw [norm.2] at hi
        have u : dn i= -d i := max_eq_left (neg_nonneg.mpr l)
        rw [abs_of_nonpos l]; linarith only [hi,u,B i (mem_univ i)]
    have sn i : 0≤s i := add_nonneg (nn i).1 (nn i).2
    have st : (∑ i,s i)=2 := by dsimp only [s]; rw [sum_add_distrib,pm,qm]; norm_num
    have coeff i : 0≤2-s i := by
      have z := single_le_sum (fun j (_ : j∈univ) => sn j) (mem_univ i); rw [st] at z; linarith
    let m := fun j i => K j i*s j*d j
    have expand i : occ p i-occ q i=(2-s i)*d i+∑ j,m j i := by
      dsimp only [occ,m,d,s]; have e : (∑ j,K j i*p j^2)-(∑ j,K j i*q j^2)=
          ∑ j,K j i*(p j+q j)*(p j-q j) := by
        rw [←sum_sub_distrib]; apply sum_congr rfl; intros; ring
      linarith only [e,show (2-(p i+q i))*(p i-q i)=2*p i-p i^2-(2*q i-q i^2) by ring]
    have bound i : (2-s i)*|d i|≤|occ p i-occ q i|+∑ j,K j i*(s j*|d j|) := by
      have e := expand i; have tri := abs_sub (occ p i-occ q i) (∑ j,m j i)
      rw [show (occ p i-occ q i)-(∑ j,m j i)=(2-s i)*d i by linarith only [e],abs_mul,
        abs_of_nonneg (coeff i)] at tri
      apply tri.trans; apply add_le_add_right; apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum; intro j _; dsimp only [m]; rw [abs_mul,abs_mul,abs_of_nonneg (kn j i),
        abs_of_nonneg (sn j)]; exact le_of_eq (mul_assoc _ _ _)
    have outbound : (∑ i,∑ j,K j i*(s j*|d j|))=∑ j,s j*|d j| := by
      rw [sum_comm]; apply sum_congr rfl; intro j _; rw [←sum_mul,km,one_mul]
    have all := sum_le_sum (s:=univ) (fun i _ => bound i)
    rw [sum_add_distrib,outbound] at all
    have lhs : (∑ i,(2-s i)*|d i|)=4*t-∑ i,s i*|d i| := by
      simp_rw [sub_mul]; rw [sum_sub_distrib,←mul_sum]; dsimp only [t,d]; ring
    rw [lhs] at all
    have total : (∑ i,s i*(t-|d i|))=2*t-∑ i,s i*|d i| := by
      simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,st]
    have lo : t*(∑ i∈out,s i)≤2*(∑ i,s i*(t-|d i|)) := by
      rw [mul_sum, mul_sum]; apply le_trans (b:=∑ i∈out,2*(s i*(t-|d i|)))
      · apply sum_le_sum; intro i hi
        nlinarith only [mul_nonneg (sn i) (sub_nonneg.mpr (half i hi))]
      · apply sum_le_sum_of_subset_of_nonneg (subset_univ _); intro i _ _
        exact mul_nonneg (by norm_num) (mul_nonneg (sn i) (sub_nonneg.mpr (ub i)))
    rw [total] at lo; have ans : t*(∑ i∈out,s i)≤err := by dsimp only [err]; linarith only [all,lo]
    refine ⟨ans,?_⟩; intro tp zero i hi
    have z : (∑ i∈out,s i)=0 := by
      apply le_antisymm _ (sum_nonneg (fun j _ => sn j))
      by_contra! positive; linarith only [ans,zero,mul_pos tp positive]
    have eq := (sum_eq_zero_iff_of_nonneg (fun j (_ : j∈out) => sn j)).mp z i hi
    dsimp only [s] at eq; exact ⟨by linarith only [eq,(nn i).1,(nn i).2],
      by linarith only [eq,(nn i).1,(nn i).2]⟩
  · intro a box p q occ
    norm_num [Fin.sum_univ_three,p,q,occ,abs_of_nonneg box.1,abs_of_nonpos (neg_nonpos.mpr box.1)]
    ring_nf; simp [abs_of_nonneg (sq_nonneg a)]; ring

end MathlibExt.Probability
