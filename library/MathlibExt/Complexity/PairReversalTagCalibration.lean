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
open Finset Real
open scoped BigOperators

/-- **A pooled repeat rate and two tag marginals test feasibility of random pair reversals.**
An ordered pair of independent draws from a finite category set is presented with its tags
interchanged independently of both draws with a fixed unknown probability $r\in[0,1/2)$.
Given distinct reported probability marginals $a,b$
and a proposed *total* repeat rate $c$, put $D=\sum_i(a_i-b_i)^2$ and
$K=\sum_i(a_i+b_i)^2-4c$. A fit exists exactly when $D\le K$ and every tag difference
fits inside its sum after attenuation by $\sqrt{D/K}$. When feasible this quantity is
the tag bias, determining both source laws and the reversal rate. No label-specific
repeat counts or cross-label pair frequencies are inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks about collision probability of a cube
density. Identification from two noisy tag marginals and a single cross-source repeat
probability is proved here. -/
theorem pair_reversal_tag_calibration {I : Type*} [Fintype I] (a b : I → ℝ) (c : ℝ)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) (j : I) (diff : a j ≠ b j) :
    let S := fun i => a i+b i; let H := fun i => a i-b i
    let D := ∑ i,(H i)^2; let K := (∑ i,(S i)^2)-4*c; let t := sqrt (D/K)
    let L := fun (p q : I → ℝ) r i => (1-r)*p i+r*q i
    let fit := fun (p q : I → ℝ) r => r∈Set.Ico (0:ℝ) (1/2) ∧ (∀ i,0≤p i ∧ 0≤q i) ∧
      (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ L p q r=a ∧ L q p r=b ∧ (∑ i,p i*q i)=c
    let ok := D≤K ∧ ∀ i,|H i|≤t*S i
    ((∃ p q r,fit p q r) ↔ ok) ∧ ∀ p q r,fit p q r →
      1-2*r=t ∧ (∀ i,p i=(S i+H i/t)/2) ∧ ∀ i,q i=(S i-H i/t)/2 := by
  classical
  intro S H D K t L fit ok
  have pd : 0<D :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr diff)⟩
  have norm (p q : I → ℝ) (pair : ∀ i,p i+q i=S i) :
      (∑ i,(p i-q i)^2)=(∑ i,(S i)^2)-4*(∑ i,p i*q i) := by
    rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [←pair]; ring
  have solve p q r (f : fit p q r) : ok ∧ 1-2*r=t ∧
      (∀ i,p i=(S i+H i/t)/2) ∧ ∀ i,q i=(S i-H i/t)/2 := by
    obtain ⟨rr,nn,_,_,l,h,z⟩ := f; let s := 1-2*r
    have ps : 0<s := by dsimp only [s]; linarith only [rr.2]
    have le : s≤1 := by dsimp only [s]; linarith only [rr.1]
    have pair i : p i+q i=S i := by
      dsimp only [S]; have v := congrFun l i; have w := congrFun h i; dsimp only [L] at v w
      linear_combination v+w
    have gap i : H i=s*(p i-q i) := by
      dsimp only [s,H]; have v := congrFun l i; have w := congrFun h i; dsimp only [L] at v w
      linear_combination w-v
    have k : (∑ i,(p i-q i)^2)=K := by dsimp only [K]; rw [←z]; exact norm p q pair
    have d : D=s^2*K := by dsimp only [D]; simp_rw [gap,mul_pow,←mul_sum,k]
    have pk : 0<K := pos_of_mul_pos_right (d ▸ pd : 0<s^2*K) (sq_nonneg _)
    have ts : t=s := by dsimp only [t]; rw [d,mul_div_cancel_right₀ _ pk.ne',sqrt_sq ps.le]
    rw [ts]; refine ⟨⟨?_,?_⟩,rfl,?_,?_⟩
    · rw [d]
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr le) (add_pos one_pos ps).le) pk.le]
    · intro i; rw [ts,gap,abs_mul,abs_of_pos ps,←pair]; apply mul_le_mul_of_nonneg_left _ ps.le
      exact abs_le.mpr ⟨by linarith only [(nn i).1],by linarith only [(nn i).2]⟩
    · intro i; rw [gap,←pair]; field_simp [ps.ne']; ring
    · intro i; rw [gap,←pair]; field_simp [ps.ne']; ring
  refine ⟨⟨fun ⟨p,q,r,f⟩ => (solve p q r f).1,?_⟩,fun p q r f => (solve p q r f).2⟩
  rintro ⟨le,all⟩; have pk := pd.trans_le le; have pt : 0<t := sqrt_pos.mpr (div_pos pd pk)
  have tt : t^2=D/K := sq_sqrt (div_pos pd pk).le
  have small : t≤1 := by have z := (div_le_one pk).mpr le; nlinarith only [z,tt,pt]
  let p := fun i => (S i+H i/t)/2; let q := fun i => (S i-H i/t)/2
  have totalS : (∑ i,S i)=2 := by dsimp only [S]; rw [sum_add_distrib,sa,sb]; norm_num
  have totalH : (∑ i,H i)=0 := by dsimp only [H]; rw [sum_sub_distrib,sa,sb,sub_self]
  have pair i : p i+q i=S i := by dsimp only [p,q]; ring
  refine ⟨p,q,(1-t)/2,⟨by linarith only [small],by linarith only [pt]⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i; obtain ⟨u,v⟩ := abs_le.mp (all i); dsimp only [p,q]
    constructor <;> field_simp <;> linarith only [u,v]
  · dsimp only [p]; rw [←sum_div,sum_add_distrib,←sum_div,totalH,totalS]; ring
  · dsimp only [q]; rw [←sum_div,sum_sub_distrib,←sum_div,totalH,totalS]; ring
  · funext i; dsimp only [L,p,q,H,S]; field_simp [pt.ne']; ring
  · funext i; dsimp only [L,p,q,H,S]; field_simp [pt.ne']; ring
  · have n := norm p q pair; have g i : p i-q i=H i/t := by dsimp only [p,q]; ring
    simp_rw [g,div_pow,←sum_div] at n; change D/t^2=_ at n
    rw [tt,div_div_eq_mul_div, mul_div_cancel_left₀ _ pd.ne'] at n
    dsimp only [K] at n; linarith only [n]

end MathlibExt.Probability
