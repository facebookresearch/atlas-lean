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

/-- **Unanimity alone minimizes worst absolute bias of a nonnegative five-sign square score.**
Estimate the squared mean of a sign from five independent readings with one common
bias. The score depends only on the minority count and is nonnegative. Writing $x$
for the squared mean, the three bin probabilities have the numerators below over 16.
Exactly one triple of payoffs attains the optimal uniform bias tolerance. The negative
bias touches that tolerance at $x=\sqrt{2/5}$, not at the fully aligned source.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, relates a sign mean to variance. The nonnegative
five-draw bias minimax theorem for the squared mean is proved here. -/
theorem five_sign_nonnegative_bias :
    let u := sqrt (2/5 : ℝ); let δ := 1/(10+10*u)
    let A := fun x : ℝ => 1+10*x+5*x^2
    let B := fun x : ℝ => 5*(1-x)*(1+3*x)
    let C := fun x : ℝ => 10*(1-x)^2
    let E := fun a b c x : ℝ => (a*A x+b*B x+c*C x)/16
    let safe := fun a b c e => 0≤a ∧ 0≤b ∧ 0≤c ∧ ∀ x∈Icc (0:ℝ) 1,|E a b c x-x|≤e
    safe (16*δ) 0 0 δ ∧ (∀ a b c e,safe a b c e → δ≤e) ∧
      ∀ a b c,safe a b c δ ↔ a=16*δ ∧ b=0 ∧ c=0 := by
  intro u δ A B C E safe
  have u2 : u^2=2/5 := sq_sqrt (by norm_num)
  have pu : 0<u := sqrt_pos.mpr (by norm_num)
  have us : u<1 := by nlinarith only [u2,pu,sq_nonneg (u-1)]
  have upper : 3/5<u := by
    by_contra! no; nlinarith only [u2,pu,mul_nonneg (sub_nonneg.mpr no) (show 0≤u+3/5 by linarith)]
  have den : 0<10+10*u := by positivity
  have pos : 0<δ := div_pos one_pos den
  have id : δ*(10+10*u)=1 := div_mul_cancel₀ _ den.ne'
  have touch : δ*(1+A u)=u := by dsimp only [A]; linear_combination u*id-5*δ*u2
  have bound a b c e (h : safe a b c e) : δ≤e ∧ (e=δ → b=0 ∧ c=0 ∧ a=16*δ) := by
    obtain ⟨na,nb,nc,all⟩ := h; have lo := (abs_le.mp (all u ⟨pu.le,us.le⟩)).1
    have hi := (abs_le.mp (all 0 ⟨le_rfl,by norm_num⟩)).2
    have cap : a+5*b+10*c≤16*e := by dsimp [E,A,B,C] at hi; linarith only [hi]
    have aa : 0<A u := by dsimp [A]; positivity
    have gb : 0<5*A u-B u := by dsimp only [A,B]; nlinarith only [pu,sq_nonneg u]
    have gc : 0<10*A u-C u := by dsimp only [A,C]; nlinarith only [pu,sq_nonneg u]
    have need : 16*u≤16*e*(1+A u)-b*(5*A u-B u)-c*(10*A u-C u) := by
      dsimp only [E] at lo; nlinarith only [mul_le_mul_of_nonneg_right cap aa.le,lo]
    have base : δ≤e := by
      by_contra! no; nlinarith only [need,touch,mul_neg_of_neg_of_pos
        (sub_neg.mpr no) (show 0<1+A u by positivity),mul_nonneg nb gb.le,mul_nonneg nc gc.le]
    refine ⟨base,?_⟩; rintro rfl
    have b0 : b=0 := by
      by_contra! ne; have p := mul_pos (lt_of_le_of_ne nb (Ne.symm ne)) gb
      nlinarith only [need,touch,p,mul_nonneg nc gc.le]
    have c0 : c=0 := by
      by_contra! ne; have p := mul_pos (lt_of_le_of_ne nc (Ne.symm ne)) gc
      nlinarith only [need,touch,p,mul_nonneg nb gb.le]
    rw [b0,c0] at cap lo; dsimp only [E] at lo
    have al : a≤16*δ := by linarith only [cap]
    refine ⟨b0,c0,le_antisymm al ?_⟩; by_contra! small
    nlinarith only [lo,touch,mul_lt_mul_of_pos_right small aa]
  have best : safe (16*δ) 0 0 δ := by
    refine ⟨by positivity,le_rfl,le_rfl,fun x hx => ?_⟩; rw [abs_le]; dsimp only [E,A]
    have lower : δ*(2+10*x+5*x^2)-x=5*δ*(x-u)^2 := by linear_combination x*id-5*δ*u2
    have cap : 15*δ≤1 := by dsimp only [δ]; field_simp; linarith only [upper]
    constructor
    · nlinarith only [lower,mul_nonneg pos.le (sq_nonneg (x-u))]
    · nlinarith only [mul_nonneg pos.le (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)),
        mul_le_mul_of_nonneg_right cap hx.1]
  refine ⟨best,fun a b c e h => (bound _ _ _ _ h).1,fun a b c => ⟨?_,?_⟩⟩
  · intro h; obtain ⟨b0,c0,a0⟩ := (bound _ _ _ _ h).2 rfl; exact ⟨a0,b0,c0⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact best

end MathlibExt.Probability
