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

/-- **Exact survival band at a second failure rate for a bounded random deadline.**
An integer deadline in $0,\ldots,N$, with $N>0$, has the same unknown law $p_i$ in
both experiments. In each experiment the trials are independent of each other and of
the deadline, with common failure probability $r$ or $r^2$, respectively.
At per-trial failure rate $r\in(0,1)$ the no-success probability is
$u=\sum_i p_i r^i$. Suppose $r^{j+1}\le u\le r^j$ with $j<N$. At failure rate $r^2$
the feasible readings form a closed interval: its lower endpoint is the chord of the
square function between $r^{j+1}$ and $r^j$, evaluated at $u$; the upper endpoint uses
$r^N$ and one. The lower equality permits only deadlines $j,j+1$, and the upper only
$0,N$, including cases where one of the endpoint masses is zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, describes independent biased bits. The full
two-reading region under a shared bounded integer deadline is proved here. -/
theorem two_deadline_survival_envelope (N j : ℕ) (jn : j < N) (r u : ℝ) (hr : r ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Icc (r ^ (j + 1)) (r ^ j)) :
    let x := fun i : Fin (N+1) => r^i.val
    let chord := fun a b : ℝ => (a+b)*u-a*b
    let lo := chord (r^(j+1)) (r^j); let hi := chord (r^N) 1
    let fit := fun p : Fin (N+1) → ℝ => (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∑ i,p i*x i)=u
    let V := fun p : Fin (N+1) → ℝ => ∑ i,p i*(r^2)^i.val
    (∀ v,(∃ p,fit p ∧ V p=v) ↔ v∈Set.Icc lo hi) ∧ ∀ p,fit p →
      (V p=lo ↔ ∀ i,p i≠0 → i.val=j ∨ i.val=j+1) ∧
      (V p=hi ↔ ∀ i,p i≠0 → i.val=0 ∨ i.val=N) := by
  classical
  intro x chord lo hi fit V
  have anti : StrictAnti (fun k : ℕ => r^k) := pow_right_strictAnti₀ hr.1 hr.2
  have sq i : (r^2)^(i:Fin (N+1)).val=(x i)^2 := by
    dsimp only [x]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have id p (hp : fit p) a b : V p-chord a b=∑ i,p i*((x i-a)*(x i-b)) := by
    have cell i : p i*((x i-a)*(x i-b))=p i*(r^2)^i.val-(a+b)*(p i*x i)+(a*b)*p i := by
      rw [sq]; ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,hp.2.2,hp.2.1,mul_one]
    dsimp only [V,chord]; ring
  let g := fun i => (x i-r^(j+1))*(x i-r^j)
  let h := fun i => (1-x i)*(x i-r^N)
  have gn i : 0≤g i := by
    rcases le_or_gt i.val j with l|s
    · exact mul_nonneg (sub_nonneg.mpr (anti.antitone (by omega)))
        (sub_nonneg.mpr (anti.antitone l))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (anti.antitone s))
        (sub_nonpos.mpr (anti.antitone s.le))
  have hn i : 0≤h i := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le))
    (sub_nonneg.mpr (anti.antitone (Nat.le_of_lt_succ i.isLt)))
  have bounds p (hp : fit p) : lo≤V p ∧ V p≤hi := by
    have l := id p hp (r^(j+1)) (r^j); change _=∑ i,p i*g i at l
    have b := id p hp (r^N) 1
    have opp i : p i*((x i-r^N)*(x i-1))= -(p i*h i) := by dsimp only [h]; ring
    simp_rw [opp,sum_neg_distrib] at b
    have nn := sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hp.1 i) (hn i))
    exact ⟨sub_nonneg.mp (l ▸ sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (gn i))),
      by change V p≤chord (r^N) 1; linarith only [b,nn]⟩
  have attain (A B : Fin (N+1)) (lt : x A<x B) (a : x A≤u) (b : u≤x B) :
      ∃ p,fit p ∧ V p=chord (x A) (x B) := by
    let t := (x B-u)/(x B-x A)
    have pt : 0≤t := div_nonneg (sub_nonneg.mpr b) (sub_pos.mpr lt).le
    have t1 : t≤1 := (div_le_one (sub_pos.mpr lt)).mpr (by linarith)
    let p := fun i : Fin (N+1) => (if i=A then t else 0)+(if i=B then 1-t else 0)
    have rel : t*(x B-x A)=x B-u := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    have nn i : 0≤p i := by dsimp only [p]; split_ifs <;> linarith only [pt,t1]
    refine ⟨p,⟨nn,?_,?_⟩,?_⟩
    · dsimp only [p]; rw [sum_add_distrib]; simp
    · dsimp only [p]; simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib]; simp; linarith only [rel]
    · dsimp only [V,p,chord]; simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib]
      simp only [sum_ite_eq',sq]; simp only [Finset.mem_univ,ite_true]
      nlinarith only [congrArg (fun z : ℝ => z*(x A+x B)) rel]
  let J : Fin (N+1) := ⟨j,by omega⟩; let K : Fin (N+1) := ⟨j+1,by omega⟩
  obtain ⟨a,ha,va⟩ := attain K J (anti (Nat.lt_succ_self j)) hu.1 hu.2
  have low : r^N≤u := (anti.antitone jn).trans hu.1
  have top : u≤1 := hu.2.trans (pow_le_one₀ hr.1.le hr.2.le)
  obtain ⟨b,hb,vb⟩ := attain (Fin.last N) 0 (by change r^N<r^0; exact anti (by omega)) low
    (by simpa [x] using top)
  change V a=lo at va; change V b=chord (r^N) (r^0) at vb; rw [pow_zero] at vb; change V b=hi at vb
  refine ⟨fun v => ⟨fun ⟨p,h,e⟩ => e ▸ bounds p h,fun hv => ?_⟩,?_⟩
  · by_cases eq : lo=hi
    · exact ⟨a,ha,va.trans (le_antisymm hv.1 (hv.2.trans_eq eq.symm))⟩
    · have lt := (hv.1.trans hv.2).lt_of_ne eq
      let t := (v-lo)/(hi-lo); have pt : 0≤t := div_nonneg (sub_nonneg.mpr hv.1) (sub_pos.mpr lt).le
      have t1 : t≤1 := (div_le_one (sub_pos.mpr lt)).mpr (by linarith only [hv.2])
      let p := fun i => (1-t)*a i+t*b i
      have mix (z : Fin (N+1) → ℝ) : (∑ i,p i*z i)=(1-t)*(∑ i,a i*z i)+t*(∑ i,b i*z i) := by
        dsimp only [p]; simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
      have nn i : 0≤p i :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (ha.1 _)) (mul_nonneg pt (hb.1 _))
      refine ⟨p,⟨nn,?_,?_⟩,?_⟩
      · have z := mix (fun _ => 1); simpa [ha.2.1,hb.2.1] using z
      · rw [mix,ha.2.2,hb.2.2]; ring
      · dsimp only [V]; rw [mix]; change (1-t)*V a+t*V b=v; rw [va,vb]
        linarith only [div_mul_cancel₀ (v-lo) (sub_pos.mpr lt).ne']
  · intro p hp
    have zero (f : Fin (N+1) → ℝ) (nf : ∀ i,0≤f i) : (∑ i,p i*f i)=0 ↔ ∀ i,p i≠0 → f i=0 := by
      rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp.1 _) (nf i))]
      simp only [Finset.mem_univ,true_implies,mul_eq_zero]
      exact forall_congr' (fun i => by tauto)
    have lg := id p hp (r^(j+1)) (r^j); change V p-lo=∑ i,p i*g i at lg
    have uh := id p hp (r^N) 1
    have opp i : p i*((x i-r^N)*(x i-1))= -(p i*h i) := by dsimp only [h]; ring
    simp_rw [opp,sum_neg_distrib] at uh; change V p-hi= -_ at uh
    have zg i : g i=0 ↔ i.val=j ∨ i.val=j+1 := by
      dsimp only [g,x]; rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,
        anti.injective.eq_iff,anti.injective.eq_iff,or_comm]
    have zh i : h i=0 ↔ i.val=0 ∨ i.val=N := by
      dsimp only [h,x]; rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,←pow_zero r,
        eq_comm (a := r^0),anti.injective.eq_iff,anti.injective.eq_iff]
    rw [←sub_eq_zero,←sub_eq_zero (a := V p) (b := hi),lg,uh,neg_eq_zero,zero _ gn,zero _ hn]
    simp only [zg,zh]; exact ⟨trivial,trivial⟩

end MathlibExt.Probability
