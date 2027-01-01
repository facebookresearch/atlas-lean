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

/-- **Ordered window endpoints characterize monotone posterior means for every prior.**
In a finite linearly ordered label set, each label has a strictly increasing score and a
nonempty closed observation window.
Given a reading, restrict the prior weights to labels whose window contains it and take
the weighted score mean. Any positive label-specific likelihood constants are absorbed
in the weights. Every nonnegative prior yields a nondecreasing posterior mean on the
readings of positive evidence if and only if both the left and the right endpoints are
nondecreasing. A prior supported on two labels suffices to expose either kind of inversion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, writes expectation under a cube density as a weighted
average. A universal monotone posterior-mean criterion for label-specific interval observations
is proved here. -/
theorem interval_posterior_order {I : Type*} [Fintype I] [LinearOrder I] (l h s : I → ℝ)
    (window : ∀ i, l i ≤ h i) (score : StrictMono s) :
    let v := fun i (z : ℝ) => if z∈Set.Icc (l i) (h i) then (1:ℝ) else 0
    let D := fun (w : I → ℝ) z => ∑ i,w i*v i z
    let N := fun (w : I → ℝ) z => ∑ i,w i*v i z*s i
    let M := fun w z => N w z/D w z
    (∀ w,(∀ i,0≤w i) → MonotoneOn (M w) {z | 0<D w z}) ↔ Monotone l ∧ Monotone h := by
  classical
  intro v D N M
  constructor
  · intro good
    have pair (i j : I) :
        let w := fun k => (if k=i then (1:ℝ) else 0)+(if k=j then 1 else 0)
        let mass := fun z => v i z+v j z
        MonotoneOn (fun z => (v i z*s i+v j z*s j)/mass z) {z | 0<mass z} := by
      intro w mass; have nn k : 0≤w k := by dsimp only [w]; split_ifs <;> norm_num
      have a z : D w z=mass z := by dsimp only [D,w,mass]; simp [add_mul,ite_mul,sum_add_distrib]
      have b z : N w z=v i z*s i+v j z*s j := by
        dsimp only [N,w]; simp [add_mul,ite_mul,sum_add_distrib]
      intro x hx z hz xz; have e := good w nn (show x∈{y | 0<D w y} by simpa only [a] using hx)
        (show z∈{y | 0<D w y} by simpa only [a] using hz) xz
      simpa only [M,a,b] using e
    have vl i : v i (l i)=1 := ite_eq_left ⟨le_rfl,window i⟩
    have vh i : v i (h i)=1 := ite_eq_left ⟨window i,le_rfl⟩
    have bin i z : v i z=0 ∨ v i z=1 := by dsimp only [v]; split_ifs <;> simp
    constructor
    · intro i j le; rcases le.eq_or_lt with eq|ij; · rw [eq]
      by_contra! bad; have z : v i (l j)=0 := ite_eq_right (fun m => bad.not_ge m.1)
      have b := pair i j; have sj := score ij
      rcases bin j (l i) with h|h <;>
        have q := b (a := l j) (b := l i) (by change 0<v i (l j)+v j (l j); rw [z,vl]; norm_num)
          (by change 0<v i (l i)+v j (l i); rw [vl,h]; norm_num) bad.le <;>
        simp only [z,vl,h] at q <;> norm_num at q <;> linarith only [q,sj]
    · intro i j le; rcases le.eq_or_lt with eq|ij; · rw [eq]
      by_contra! bad; have z : v j (h i)=0 := ite_eq_right (fun m => bad.not_ge m.2)
      have b := pair i j; have sj := score ij
      rcases bin i (h j) with hi|hi <;>
        have q := b (a := h j) (b := h i) (by change 0<v i (h j)+v j (h j); rw [vh,hi]; norm_num)
          (by change 0<v i (h i)+v j (h i); rw [vh,z]; norm_num) bad.le <;>
        simp only [z,vh,hi] at q <;> norm_num at q <;> linarith only [q,sj]
  · rintro ⟨ml,mh⟩ w pw x hx z hz xz
    have minors i j (ij : i≤j) : 0≤v i x*v j z-v j x*v i z := by
      by_cases a : x∈Set.Icc (l j) (h j) <;> by_cases b : z∈Set.Icc (l i) (h i)
      · have c : x∈Set.Icc (l i) (h i) := ⟨(ml ij).trans a.1,xz.trans b.2⟩
        have d : z∈Set.Icc (l j) (h j) := ⟨a.1.trans xz,b.2.trans (mh ij)⟩
        simp only [v,ite_eq_left a,ite_eq_left b,ite_eq_left c,ite_eq_left d]; norm_num
      all_goals dsimp only [v]; split_ifs <;> norm_num
    have pos i j : 0≤w i*w j*((s j-s i)*(v i x*v j z-v j x*v i z)) := by
      apply mul_nonneg (mul_nonneg (pw i) (pw j)); rcases le_total i j with le|le
      · exact mul_nonneg (sub_nonneg.mpr (score.monotone le)) (minors i j le)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (score.monotone le))
          (by linarith only [minors j i le])
    let L := fun (i j : I) => w i*v i x*(w j*v j z*s j)-w i*v i z*(w j*v j x*s j)
    have cell i j : L i j+L j i=w i*w j*((s j-s i)*(v i x*v j z-v j x*v i z)) := by dsimp [L]; ring
    have g := sum_nonneg (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => pos i j))
    simp_rw [←cell,sum_add_distrib] at g
    have val : (∑ i,∑ j,L i j)=D w x*N w z-D w z*N w x := by
      dsimp only [L,D,N]; simp_rw [sum_sub_distrib,←mul_sum,←sum_mul]
    have swap : (∑ i,∑ j,L j i)=∑ i,∑ j,L i j := sum_comm
    rw [swap,val] at g; apply (div_le_div_iff₀ hx hz).mpr; linarith only [g]

end MathlibExt.Probability
