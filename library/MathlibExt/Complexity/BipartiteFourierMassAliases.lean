/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Normalized mass aliases for the cross-class distances of an evaluation simplex.**
In the weighted finite function space, the squared distance between the evaluation
representers at distinct atoms of masses $p,q$ is $1/p+1/q$: their supports are disjoint.
Suppose one knows these distances only across a partition into two nonempty classes.
All compatible normalized probabilities consist of the original vector and one reciprocal
shift of it. These two vectors coincide exactly when the two class sums of squared masses
agree. Each distinct alternative changes every cross-class pair of masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.7, p. 209, requires an orthonormal contrast basis including
the constant. The probability-normalized ambiguity of cross-class squared distances in the
finite evaluation simplex is proved here. -/
theorem bipartite_fourier_mass_aliases {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I) (b : J) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (pa : ∀ i, p i ≤ p a) (qb : ∀ j, q j ≤ q b) (unit : (∑ i, p i) + (∑ j, q j) = 1) :
    let A := fun (t : ℝ) i => 1/(1/p i+t); let B := fun (t : ℝ) j => 1/(1/q j-t)
    let read := fun (u : I → ℝ) (v : J → ℝ) i j => 1/u i+1/v j
    ∃ t, (∀ i,0<A t i) ∧ (∀ j,0<B t j) ∧ (∑ i,A t i)+(∑ j,B t j)=1 ∧
      (t=0 ↔ (∑ i,p i^2)=∑ j,q j^2) ∧ (A t a=p a ↔ t=0) ∧
      ∀ u v,(∀ i,0<u i) → (∀ j,0<v j) → (∑ i,u i)+(∑ j,v j)=1 →
        (read u v=read p q ↔ (u=p ∧ v=q) ∨ (u=A t ∧ v=B t)) := by
  classical
  intro A B read
  have first {T : Type} [Fintype T] (x : T → ℝ) (pos : ∀ i,0<x i) i : x i≤∑ j,x j :=
    single_le_sum (fun j _ => (pos j).le) (mem_univ i)
  have smallA : p a<1 := by linarith only [unit,first p hp a,first q hq b,hq b]
  have smallB : q b<1 := by linarith only [unit,first q hq b,first p hp a,hp a]
  let L := 1-1/p a; let R := 1/q b-1; let S := Icc L R
  have ll : L<0 := sub_neg.mpr ((one_lt_div (hp a)).mpr (by linarith))
  have rr : 0<R := sub_pos.mpr ((one_lt_div (hq b)).mpr (by linarith))
  have zS : 0∈S := ⟨ll.le,rr.le⟩
  have boundA i := one_div_le_one_div_of_le (hp i) (pa i)
  have boundB j := one_div_le_one_div_of_le (hq j) (qb j)
  have da x (hx : x∈S) i : 0<1/p i+x := by
    have h := hx.1; dsimp only [L] at h; linarith only [h,boundA i]
  have db x (hx : x∈S) j : 0<1/q j-x := by
    have h := hx.2; dsimp only [R] at h; linarith only [h,boundB j]
  have posA x hx i : 0<A x i := one_div_pos.mpr (da x hx i)
  have posB x hx j : 0<B x j := one_div_pos.mpr (db x hx j)
  let mass := fun x => (∑ i,A x i)+(∑ j,B x j)
  let G := fun x => (∑ j,q j*B x j)-(∑ i,p i*A x i)
  have eq x (hx : x∈S) : mass x-1=x*G x := by
    have la i : A x i-p i= -x*(p i*A x i) := by
      have e := div_mul_cancel₀ (1:ℝ) (da x hx i).ne'; change A x i*(1/p i+x)=1 at e
      field_simp [(hp i).ne'] at e; linear_combination e
    have lb j : B x j-q j=x*(q j*B x j) := by
      have e := div_mul_cancel₀ (1:ℝ) (db x hx j).ne'; change B x j*(1/q j-x)=1 at e
      field_simp [(hq j).ne'] at e; linear_combination e
    have sa := Finset.sum_congr (s₁ := univ) rfl (fun i _ => la i)
    have sb := Finset.sum_congr (s₁ := univ) rfl (fun j _ => lb j)
    simp only [sum_sub_distrib,←mul_sum] at sa sb; dsimp only [mass,G]; linarith only [unit,sa,sb]
  have hL : L∈S := ⟨le_rfl,ll.le.trans rr.le⟩; have hR : R∈S := ⟨ll.le.trans rr.le,le_rfl⟩
  have lo : G L<0 := by
    have h : A L a=1 := by dsimp only [A,L]; ring_nf
    have e := eq L hL; have v : 0<L*G L := by
      rw [←e]; dsimp only [mass]
      linarith only [first _ (posA L hL) a,first _ (posB L hL) b,h,posB L hL b]
    exact (mul_pos_iff.mp v).resolve_left (by intro q; linarith only [q.1,ll]) |>.2
  have hi : 0<G R := by
    have h : B R b=1 := by dsimp only [B,R]; ring_nf
    have e := eq R hR; have v : 0<R*G R := by
      rw [←e]; dsimp only [mass]
      linarith only [first _ (posA R hR) a,first _ (posB R hR) b,h,posA R hR a]
    exact pos_of_mul_pos_right v rr.le
  have inc : StrictMonoOn G S := by
    intro x hx y hy xy
    have up j : q j*B x j<q j*B y j := mul_lt_mul_of_pos_left
      (one_div_lt_one_div_of_lt (db y hy j) (sub_lt_sub_left xy _)) (hq j)
    have down i : p i*A y i<p i*A x i := mul_lt_mul_of_pos_left
      (one_div_lt_one_div_of_lt (da x hx i) (add_lt_add_right xy _)) (hp i)
    exact sub_lt_sub (sum_lt_sum (fun j _ => (up j).le) ⟨b,mem_univ _,up b⟩)
      (sum_lt_sum (fun i _ => (down i).le) ⟨a,mem_univ _,down a⟩)
  have ct : ContinuousOn G S := by
    apply ContinuousOn.sub <;> apply continuousOn_finsetSum <;> intro i _
    all_goals apply continuousOn_const.mul
    · exact continuousOn_const.div (by fun_prop) (fun x hx => (db x hx i).ne')
    · exact continuousOn_const.div (by fun_prop) (fun x hx => (da x hx i).ne')
  obtain ⟨t,ht,gt⟩ := intermediate_value_Icc hL.2 ct ⟨lo.le,hi.le⟩
  have unique x (hx : x∈S) : mass x=1 ↔ x=0 ∨ x=t := by
    rw [←sub_eq_zero,eq x hx,mul_eq_zero]; exact or_congr_right
      ⟨fun e => inc.injOn hx ht (e.trans gt.symm),fun e => e ▸ gt⟩
  have val : G 0=(∑ j,q j^2)-(∑ i,p i^2) := by simp [G,A,B,sq]
  refine ⟨t,posA t ht,posB t ht,(unique t ht).mpr (.inr rfl),?_,?_,?_⟩
  · constructor
    · intro e; rw [e,val] at gt; exact (sub_eq_zero.mp gt).symm
    · intro h; exact inc.injOn ht zS (by rw [gt,val,h,sub_self])
  · constructor
    · intro h; have z := (div_eq_iff (da t ht a).ne').mp h; field_simp [(hp a).ne'] at z
      exact (mul_eq_zero.mp (show p a*t=0 by linear_combination -z)).resolve_left (hp a).ne'
    · rintro rfl; simp [A]
  · intro u v pu pv sum; constructor
    · intro obs; let x := 1/u a-1/p a
      have ea i : 1/u i=1/p i+x := by
        have z := congrFun (congrFun obs i) b; have y := congrFun (congrFun obs a) b
        dsimp only [read] at z y; dsimp only [x]; linarith only [z,y]
      have eb j : 1/v j=1/q j-x := by
        have z := congrFun (congrFun obs a) j; dsimp only [read] at z; dsimp only [x]
        linarith only [z]
      have cap i : u i≤1 := by linarith only [first u pu i,first v pv b,pv b,sum]
      have cap' j : v j≤1 := by linarith only [first v pv j,first u pu a,pu a,sum]
      have hx : x∈S := by
        constructor <;> dsimp only [L,R]
        · linarith only [ea a,(show 1≤1/u a from (one_le_div (pu a)).mpr (cap a))]
        · linarith only [eb b,(show 1≤1/v b from (one_le_div (pv b)).mpr (cap' b))]
      have eu : u=A x := by funext i; dsimp only [A]; rw [←ea]; simp
      have ev : v=B x := by funext j; dsimp only [B]; rw [←eb]; simp
      rw [eu,ev] at sum; rcases (unique x hx).mp sum with z|z
      · left; rw [eu,ev,z]; simp [A,B]
      · right; exact ⟨eu.trans (congrArg A z),ev.trans (congrArg B z)⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · rfl
      funext i j; dsimp only [read,A,B]; simp

end MathlibExt.Probability
