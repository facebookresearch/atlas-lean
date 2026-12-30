/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset

/-- **Two required detections force either complete concentration or an exactly balanced split.**
Allocate $2m$ attempts, $m\ge2$, between two independent laboratories. Each is active
with the same probability strictly between zero and one; all its attempts otherwise fail.
Conditional on activity the attempts are independent with success probability $1-q$,
$0<q<1$. Maximize the chance of two or more detections in total. If
$\sum_{j=0}^{m-1}q^j>2m q^{m-1}$, equal splitting is uniquely optimal. With the reverse
strict inequality only the two allocations putting every attempt in one lab maximize.
At equality only those three allocations maximize. The comparison is independent of
activation probability: the both-active and both-silent cases do not depend on the split.
The regression counts the original observations, including the four activity patterns.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws. The sharp
all-or-balanced allocation and exclusion of intermediate optima are derived here. -/
theorem two_detection_allocation_jump (m : ℕ) (hm : 2 ≤ m) (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    let F := fun i : ℕ => 1-q^i-(i:ℝ)*(1-q)*q^(i-1)
    let score := fun i => F i+F (2*m-i)
    let t := (∑ j∈range m,q^j)-2*m*q^(m-1)
    ∀ i≤2*m,(∀ j≤2*m,score j≤score i) ↔
      ((i=0 ∨ i=2*m) ∧ t≤0) ∨ (i=m ∧ 0≤t) := by
  intro F score t
  have pos j := pow_pos hq.1 j
  have step i : F (i+1)-F i=(i:ℝ)*(1-q)^2*q^(i-1) := by
    cases i with
    | zero => simp [F]
    | succ i =>
      dsimp only [F]; simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring
  let z := fun j : ℕ => (j:ℝ)*(1+q^j)/(1-q^j)
  have dn j (pj : 0<j) := sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 pj.ne')
  have geo (n : ℕ) : 0≤1-q^(2*n+1)-(2*n+1:ℝ)*q^n*(1-q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ip := mul_nonneg hq.1.le ih
      have rest := mul_nonneg (sub_pos.mpr hq.2).le (sq_nonneg (1-q^(n+1)))
      rw [show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add,pow_two,pow_succ]
      push_cast; simp only [pow_succ,pow_zero,one_mul] at ip rest ⊢
      rw [show 2*n=n+n by omega,pow_add] at ip ⊢; nlinarith only [ip,rest]
  have strict n (pn : 0<n) : z n<z (n+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pn.ne'
    apply (div_lt_div_iff₀ (dn _ (by omega)) (dn _ (by omega))).mpr
    have e := mul_nonneg hq.1.le (geo j)
    have f := mul_pos (sub_pos.mpr hq.2) (sq_pos_of_pos (dn (j+1) (by omega)))
    rw [show 2*j+1=j+j+1 by omega,pow_succ,pow_add] at e
    simp only [pow_succ,pow_zero,one_mul,Nat.cast_succ] at f ⊢; nlinarith only [e,f]
  have rising {n N : ℕ} (pn : 0<n) (lt : n<N) : z n<z N := by
    induction N,lt using Nat.le_induction with
    | base => exact strict n pn
    | succ j lt ih => exact ih.trans (strict j (by omega))
  let d := fun i : ℕ => score (i+1)-score i
  have sign i (im : i<m) :
      ((0≤d i ↔ z (2*m-1-2*i)≤(2*m-1:ℕ)) ∧ (0<d i ↔ z (2*m-1-2*i)<(2*m-1:ℕ))) := by
    let j := 2*m-1-i; let n := j-i
    have jn : j=i+n := by dsimp only [j,n]; omega
    have N : i+j=2*m-1 := by dsimp only [j]; omega
    have nn : n=2*m-1-2*i := by dsimp only [n,j]; omega
    have pn : 0<n := by dsimp only [n,j]; omega
    have ds : d i*q=((i:ℝ)-(j:ℝ)*q^n)*(1-q)^2*q^i := by
      change (F (i+1)+F (2*m-(i+1))-(F i+F (2*m-i)))*q=_
      rw [show 2*m-(i+1)=j by dsimp only [j]; omega,show 2*m-i=j+1 by dsimp only [j]; omega]
      have diffAt k : (F (k+1)-F k)*q=(k:ℝ)*(1-q)^2*q^k := by
        rw [step]; cases k <;> simp [pow_succ]; ring
      have u := diffAt i; have v := diffAt j
      have e : q^j=q^i*q^n := by rw [jn,pow_add]
      rw [e] at v; linear_combination u-v
    have lin : ((2*m-1:ℕ):ℝ)*(1-q^n)-(n:ℝ)*(1+q^n)=2*((i:ℝ)-j*q^n) := by
      rw [←N,jn]; push_cast; ring
    have factor := mul_pos (sq_pos_of_pos (sub_pos.mpr hq.2)) (pos i)
    have rel : d i*(2*q)=(((2*m-1:ℕ):ℝ)*(1-q^n)-(n:ℝ)*(1+q^n))*((1-q)^2*q^i) := by
      rw [lin]; linear_combination 2*ds
    rw [←nn]; dsimp only [z]; rw [div_le_iff₀ (dn _ pn),div_lt_iff₀ (dn _ pn)]
    constructor
    · rw [←mul_nonneg_iff_of_pos_right (mul_pos (by norm_num : (0:ℝ)<2) hq.1),rel,
        mul_nonneg_iff_of_pos_right factor,sub_nonneg]
    · rw [←mul_pos_iff_of_pos_right (mul_pos (by norm_num : (0:ℝ)<2) hq.1),rel,
        mul_pos_iff_of_pos_right factor,sub_pos]
  have noPeak i (pi : 0 < i) (im : i<m) : score i < max (score (i-1)) (score (i+1)) := by
    by_cases l : d (i-1)<0
    · have eq : i-1+1=i := by omega
      dsimp only [d] at l; rw [eq] at l; exact (sub_neg.mp l).trans_le (le_max_left _ _)
    · have e := (sign (i-1) (by omega)).1.mp (le_of_not_gt l)
      have lt := rising (show 0<2*m-1-2*i by omega) (show 2*m-1-2*i<2*m-1-2*(i-1) by omega)
      exact (sub_pos.mp ((sign i im).2.mpr (lt.trans_le e))).trans_le (le_max_right _ _)
  have flip i (hi : i≤2*m) : score (2*m-i)=score i := by
    dsimp only [score]; rw [show 2*m-(2*m-i)=i by omega,add_comm]
  have candidates i (hi : i≤2*m) (h : ∀ j≤2*m,score j≤score i) : i=0 ∨ i=m ∨ i=2*m := by
    have excl j (p : 0<j) (jm : j<m) (e : score j=score i) : False := by
      exact (not_lt_of_ge (max_le (h (j-1) (by omega)) (h (j+1) (by omega)))) (e ▸ noPeak j p jm)
    by_contra! ne; rcases lt_or_gt_of_ne ne.2.1 with lt|gt
    · exact excl i (by omega) lt rfl
    · exact excl (2*m-i) (by omega) (by omega) (flip i hi)
  have gap : score m-score 0=(1-q^m)*(1-q)*t := by
    have G := geom_sum_mul q m; have pq : q^(m-1)*q=q^m := by rw [←pow_succ,show m-1+1=m by omega]
    dsimp only [score,F,t]; rw [show 2*m-m=m by omega,Nat.sub_zero]
    rw [show 2*m=m+m by omega,show m+m-1=m+(m-1) by omega,pow_add,pow_add]; push_cast
    simp only [pow_zero,zero_mul,sub_self]
    linear_combination (1-q^m)*G
  have win i (hi : i≤2*m) (h : max (score 0) (score m)≤score i) j (hj : j≤2*m) :
      score j≤score i := by
    obtain ⟨a,ha,best⟩ := (range (2*m+1)).exists_max_image score (by simp)
    have bound t (p : t≤2*m) := best t (mem_range.mpr (by omega : t<2*m+1))
    have ca := candidates a (by have := mem_range.mp ha; omega) bound
    have L := (le_max_left _ _).trans h; have R := (le_max_right _ _).trans h
    rcases ca with rfl|rfl|rfl
    · exact (bound _ hj).trans L
    · exact (bound _ hj).trans R
    · have e := flip 0 (by omega); rw [Nat.sub_zero] at e; exact (bound _ hj).trans (e.le.trans L)
  have pos := mul_pos (dn m (by omega)) (sub_pos.mpr hq.2)
  have left : score m≤score 0 ↔ t≤0 := by
    rw [←sub_nonpos,gap]; constructor
    · intro h; exact le_of_not_gt (fun bad => (mul_pos pos bad).not_ge h)
    · exact fun e => mul_nonpos_of_nonneg_of_nonpos pos.le e
  have right : score 0≤score m ↔ 0≤t := by rw [←sub_nonneg,gap,mul_nonneg_iff_of_pos_left pos]
  intro i hi; have endEq := flip 0 (by omega); rw [Nat.sub_zero] at endEq
  constructor
  · intro h; rcases candidates i hi h with rfl|rfl|rfl
    · exact Or.inl ⟨Or.inl rfl,left.mp (h m (by omega))⟩
    · exact Or.inr ⟨rfl,right.mp (h 0 (by omega))⟩
    · exact Or.inl ⟨Or.inr rfl,left.mp ((h m (by omega)).trans endEq.le)⟩
  · rintro (⟨rfl|rfl,le⟩|⟨rfl,le⟩)
    · exact win _ hi (max_le le_rfl (left.mpr le))
    · exact win _ hi ((max_le le_rfl (left.mpr le)).trans endEq.ge)
    · exact win _ hi (max_le (right.mpr le) le_rfl)

end MathlibExt.Probability
