/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **A pooled refund breaks balanced tag ambiguity exactly when a block mixes the two signs.**
Two independent categorical sources have a known positive midpoint law. At each label their
masses are the midpoint times $1+x$ and $1-x$, with either known orientation and $0<x<1$.
Each sign carries half the midpoint mass. Tags may be exchanged: their positive bias is at
most one. Named agreements are paid with one unknown efficiency in $(0,1]$. Let $v>0$ be
the relative tag contrast and $k$ the paid fine agreement at a name divided by its squared
midpoint mass. Thus $0<k<1$. For a finite partition, $U_i,V_i$ are its nonnegative positive-
and negative-sign midpoint totals respectively, each summing to one half. An extra counter
reports paid agreement after replacing each name by its block. At fixed $v,k$, exactly the
contrasts $v\le x$ with $x^2\le1-k$ fit before this counter; each sets both instrument
parameters uniquely. A mixed block makes the counter strictly increasing over those
contrasts and separates every fit. Without a mixed block the counter is constant, even
when several different contrasts fit. Thus a singleton initial interval requires no test.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The partition test and contrast interval are derived here. -/
theorem pooled_refund_balanced_tag_contrasts {I : Type*} [Fintype I] (u w : I → ℝ)
    (nn : ∀ i, 0 ≤ u i ∧ 0 ≤ w i) (mass : (∑ i, u i) = 1 / 2 ∧ (∑ i, w i) = 1 / 2)
    (v k : ℝ) (pv : 0 < v) (pk : k ∈ Ioo (0 : ℝ) 1) :
    let fit := fun x t h : ℝ => x ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioc (0 : ℝ) 1 ∧ h ∈ Ioc (0 : ℝ) 1 ∧
      t*x=v ∧ h*(1-x^2)=k
    let signal := fun x h : ℝ => ∑ i,h*((u i+w i)+x*(u i-w i))*((u i+w i)-x*(u i-w i))
    let cells := ∑ i,(u i-w i)^2
    let cross := ∑ i,u i*w i
    (∀ x t h,fit x t h ↔ v≤x ∧ x^2≤1-k ∧ t=v/x ∧ h=k/(1-x^2)) ∧
    (∀ x t h,fit x t h → signal x h=k*cells+4*h*cross) ∧
    (∀ x t h y s g,fit x t h → fit y s g → x<y →
      ((signal x h<signal y g ↔ ∃ i,0<u i ∧ 0<w i) ∧
        (signal x h=signal y g ↔ ∀ i,u i=0 ∨ w i=0))) ∧
    (∀ x, (∑ i,((u i+w i)+x*(u i-w i)))=1 ∧ (∑ i,((u i+w i)-x*(u i-w i)))=1) := by
  classical
  intro fit signal cells cross
  have exactFit x t h : fit x t h ↔ v≤x ∧ x^2≤1-k ∧ t=v/x ∧ h=k/(1-x^2) := by
    constructor
    · rintro ⟨xx,tt,hh,eq,rr⟩
      have den : 0<1-x^2 := by
        nlinarith only [mul_pos (sub_pos.mpr xx.2) (add_pos zero_lt_one xx.1)]
      refine ⟨?_,?_,(eq_div_iff xx.1.ne').mpr eq,(eq_div_iff den.ne').mpr rr⟩
      · rw [←eq]; simpa using mul_le_mul_of_nonneg_right tt.2 xx.1.le
      · have e := mul_le_mul_of_nonneg_right hh.2 den.le; linarith only [e,rr]
    · rintro ⟨vx,cap,rfl,rfl⟩; have px := pv.trans_le vx
      have z : 0<1-x^2 := by linarith only [pk.1,cap]
      refine ⟨⟨px,?_⟩,⟨div_pos pv px,(div_le_one px).mpr vx⟩,
        ⟨div_pos pk.1 z,(div_le_one z).mpr (by linarith only [cap])⟩,
        div_mul_cancel₀ _ px.ne',div_mul_cancel₀ _ z.ne'⟩
      by_contra! fail; nlinarith only [fail,z,sq_nonneg (x-1)]
  have identity x t h (f : fit x t h) : signal x h=k*cells+4*h*cross := by
    dsimp only [signal,cells,cross]; rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro i _; linear_combination (u i-w i)^2*f.2.2.2.2
  have non : 0≤cross := sum_nonneg fun i _ => mul_nonneg (nn i).1 (nn i).2
  have mixed : 0<cross ↔ ∃ i,0<u i ∧ 0<w i := by
    constructor
    · contrapose!; intro none; have z : cross=0 := by
        apply sum_eq_zero; intro i _; by_cases p : 0<u i
        · rw [le_antisymm (none i p) (nn i).2,mul_zero]
        · rw [le_antisymm (not_lt.mp p) (nn i).1,zero_mul]
      exact z.le
    · rintro ⟨i,p,q⟩; exact (mul_pos p q).trans_le (single_le_sum (s:=univ)
        (fun j _ => mul_nonneg (nn j).1 (nn j).2) (mem_univ i))
  refine ⟨exactFit,identity,?_,?_⟩
  · intro x t h y s g f b lt; have xx := f.1; have yy := b.1
    have sq : x^2<y^2 := by nlinarith only [mul_pos (sub_pos.mpr lt) (add_pos yy.1 xx.1)]
    have gain : h<g := by
      have zx : 0<1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr xx.2) (add_pos zero_lt_one xx.1)]
      by_contra! not; have l := mul_le_mul_of_nonneg_right not zx.le
      have r := mul_lt_mul_of_pos_left (sub_lt_sub_left sq 1) b.2.2.1.1
      linarith only [l,r,f.2.2.2.2,b.2.2.2.2]
    rw [identity _ _ _ f,identity _ _ _ b]; have m : 0<4*(g-h) := by linarith only [gain]
    constructor
    · rw [←mixed]; constructor
      · intro l; by_contra! z; have q := le_antisymm z non; rw [q] at l; linarith only [l]
      · intro p; nlinarith only [mul_pos m p]
    · constructor
      · intro eq i; by_contra! z; have p := mixed.mpr ⟨i,lt_of_le_of_ne (nn i).1 z.1.symm,
            lt_of_le_of_ne (nn i).2 z.2.symm⟩; nlinarith only [eq,mul_pos m p]
      · intro pure; have z : cross=0 := by
          apply sum_eq_zero; intro i _; rcases pure i with l|r
          · rw [l,zero_mul]
          · rw [r,mul_zero]
        simp only [z,mul_zero]
  · intro x; simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,mass.1,mass.2]; norm_num

end MathlibExt.Probability
