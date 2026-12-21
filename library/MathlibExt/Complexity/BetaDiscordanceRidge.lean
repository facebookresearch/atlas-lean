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
open Real Set

/-- **Pair disagreement and four-trial balance can fit two beta concentrations.**
Fix half the pair disagreement at $h\in(0,1/4)$ for iid bits conditional on a beta
bias. This leaves concentrations $t\ge4h/(1-4h)$ and allows the beta mean to vary.
After dividing four-trial balance by $6h$, the reading has one interior maximum.
For admissible $t,u$, the readings agree exactly when $u=t$ or
$u=((6h-1)t+6h+1)/((1-4h)t-(6h-1))$, a fractional-linear partner of $t$. These alternatives
coincide at the maximum.

Exercise 8.31(a) of the source asks about bits drawn independently given a uniformly chosen
common bias; it motivates the uniform-bias case. The beta-family classification along a fixed
pair-disagreement level is derived here.

Source: [R. O'Donnell, *Analysis of Boolean Functions*
(Exercise 8.31(a), p. 239)][odonnell2021boolean]. -/
theorem beta_discordance_ridge (h : ℝ) (ph : 0 < h) (hq : h < 1 / 4) :
    let a := 1-4*h; let b := 6*h-1; let c := 6*h+1; let l := 4*h/a
    let R := fun t : ℝ => (t+1)*(h*t+1)/((t+2)*(t+3))
    let twin := fun t => (b*t+c)/(a*t-b); let z := (b+sqrt (b^2+a*c))/a
    let fit := fun p t : ℝ => p∈Ioo (0:ℝ) 1 ∧ 0<t ∧ p*(1-p)*t/(t+1)=h
    let V := fun p t : ℝ => 6*(p*t)*((1-p)*t)*(p*t+1)*((1-p)*t+1)/
      (t*(t+1)*(t+2)*(t+3))
    (∀ t,(∃ p,fit p t) ↔ l≤t) ∧ (∀ p t,fit p t → V p t=6*h*R t) ∧ l<z ∧
      (∀ t≥l,R t≤R z ∧ (R t=R z ↔ t=z)) ∧
      ∀ t≥l,∀ u≥l,R u=R t ↔ u=t ∨ u=twin t := by
  intro a b c l R twin z fit V
  have pa : 0<a := by dsimp only [a]; linarith only [hq]
  have pc : 0<c := by dsimp only [c]; linarith only [ph]
  have pl : 0<l := div_pos (by positivity) pa
  have ll : l*a=4*h := div_mul_cancel₀ _ pa.ne'
  have pole t (ht : l≤t) : 0<a*t-b := by
    have e := mul_le_mul_of_nonneg_right ht pa.le; dsimp only [b]; linarith only [e,ll,hq]
  have rad : 0<b^2+a*c := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos pa pc)
  have root : (z*a-b)^2=b^2+a*c := by
    dsimp only [z]; rw [div_mul_cancel₀ _ pa.ne']; simp only [add_sub_cancel_left,sq_sqrt rad.le]
  have pos : 0<z*a-b := by
    dsimp only [z]; rw [div_mul_cancel₀ _ pa.ne',add_sub_cancel_left]; exact sqrt_pos.mpr rad
  have eq : a*z^2-2*b*z-c=0 := by apply mul_left_cancel₀ pa.ne'; linear_combination root
  have middle : l<z := by
    have zz : (l*a-b)^2<b^2+a*c := by
      rw [ll]; dsimp only [a,b,c]
      nlinarith only [mul_pos (show 0<1-4*h by linarith) (show 0<1-2*h by linarith)]
    have lt : l*a-b<z*a-b := by rw [←root] at zz; nlinarith only [zz,pos,sq_nonneg (l*a-b-(z*a-b))]
    apply (mul_lt_mul_iff_left₀ pa).mp; linarith only [lt]
  let N := fun t : ℝ => (t+1)*(h*t+1); let D := fun t : ℝ => (t+2)*(t+3)
  have dp t (ht : l≤t) : 0<D t := by have := pl.trans_le ht; dsimp only [D]; positivity
  have factor x y : N x*D y-N y*D x=(x-y)*(-a*x*y+b*(x+y)+c) := by dsimp only [N,D,a,b,c]; ring
  refine ⟨fun t => ⟨?_,?_⟩,?_,middle,?_,?_⟩
  · rintro ⟨p,_,pt,fit⟩; have e := (div_eq_iff (add_pos pt one_pos).ne').mp fit
    apply (div_le_iff₀ pa).mpr; dsimp only [a]
    nlinarith only [mul_nonneg pt.le (sq_nonneg (2*p-1)),e]
  · intro ht; have pt := pl.trans_le ht
    let g := h*(t+1)/t; have pg : 0<g := div_pos (mul_pos ph (add_pos pt one_pos)) pt
    have v : 0≤1-4*g := by
      have e := (div_le_iff₀ pa).mp ht; dsimp only [g,a] at *; field_simp [pt]; linarith only [e]
    let w := sqrt (1-4*g); have e := sq_sqrt v; have nn := sqrt_nonneg (1-4*g)
    change w^2=_ at e; change 0≤w at nn
    have small : w<1 := by nlinarith only [e,pg,nn,sq_nonneg (w-1)]
    refine ⟨(1-w)/2,⟨by linarith only [small],by linarith only [nn]⟩,pt,?_⟩
    apply (div_eq_iff (add_pos pt one_pos).ne').mpr
    have v : g*t=h*(t+1) := div_mul_cancel₀ _ pt.ne'; linear_combination -t*e/4+v
  · rintro p t ⟨_,pt,s⟩; have e := (div_eq_iff (add_pos pt one_pos).ne').mp s
    dsimp only [V,R]; field_simp; linear_combination (p*(1-p)*t^2+h*t*(t+1)+t+1)*e
  · intro t ht; have zD := dp z middle.le; have tD := dp t ht
    have diff : N t*D z-N z*D t= -(a*z-b)*(t-z)^2 := by
      rw [factor]; linear_combination -(t-z)*eq
    have hP := pole z middle.le
    refine ⟨(div_le_div_iff₀ tD zD).mpr (by
      nlinarith only [diff,mul_nonneg hP.le (sq_nonneg (t-z))]),?_⟩
    constructor
    · intro same; have e := (div_eq_div_iff tD.ne' zD.ne').mp same
      have v : (a*z-b)*(t-z)^2=0 := by linarith only [e,diff]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left hP.ne'))
    · rintro rfl; rfl
  · intro t ht u hu; rw [show R u=N u/D u from rfl,show R t=N t/D t from rfl,
      div_eq_div_iff (dp _ hu).ne' (dp _ ht).ne',←sub_eq_zero,factor,mul_eq_zero,sub_eq_zero]
    apply or_congr_right; change _ ↔ u=(b*t+c)/(a*t-b)
    rw [eq_div_iff (pole _ ht).ne']; constructor <;> intro e <;> linarith only [e]

end MathlibExt.Probability
