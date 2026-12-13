/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A rare middle arrival forces the named first-arrival chance into two separated bands.**
In a size-biased ordering of three positive masses, measure only the probability $m$
that one specified label appears second, with $0<m<1/3$. Require the other two rates
to be different. The first-arrival probability of the named label can lie in either
of two nonempty open intervals, not between them. Every feasible first probability
fixes the other two probabilities up to interchange; they are listed in increasing order.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses a random ordering of coordinates. The
inverse for the middle of a size-biased ordering is proved here. -/
theorem rare_middle_arrival_bands (m : ℝ) (pos : 0 < m) (rare : m < 1 / 3) :
    let M := fun a b c : ℝ => b*a/(1-b)+c*a/(1-c)
    let fit := fun a b c : ℝ => 0<a ∧ 0<b ∧ b<c ∧ a+b+c=1 ∧ M a b c=m
    let d := sqrt ((2-m)^2-8*m); let l := (2-m-d)/4; let h := (2-m+d)/4
    let P := fun a => a*(1-a-m)/(m+2*a); let B := fun a => (1-a-sqrt ((1-a)^2-4*P a))/2
    0<l ∧ l<1/2 ∧ 1/2<h ∧ h<1-m ∧ ∀ a : ℝ,
      ((∃ b c,fit a b c) ↔ a∈Ioo 0 l ∨ a∈Ioo h (1-m)) ∧
        ∀ b c,fit a b c → b=B a ∧ c=1-a-B a := by
  intro M fit d l h P B
  have dd : 0<(2-m)^2-8*m := by nlinarith only [rare,sq_nonneg m]
  have pd : 0<d := sqrt_pos.mpr dd; have sd : d^2=(2-m)^2-8*m := sq_sqrt dd.le
  let q := fun a : ℝ => 2*a^2-(2-m)*a+m
  have factor t : q t=2*(t-l)*(t-h) := by dsimp only [q,l,h]; linear_combination sd/8
  have lh : l<h := by dsimp only [l,h]; linarith only [pd]
  have mid : 2*(1/2-l)*(1/2-h)<0 := by rw [←factor]; dsimp only [q]; linarith only [rare]
  have gap : l<1/2 ∧ 1/2<h := by
    rcases mul_neg_iff.mp mid with f|f <;> constructor <;> nlinarith only [f.1,f.2,lh]
  have lp : 0<l := by
    have f := factor 0; dsimp only [q] at f
    by_contra! no; have ph : 0≤h := by linarith only [gap.2]
    nlinarith only [f,pos,mul_nonpos_of_nonpos_of_nonneg no ph]
  have hr : h<1-m := by
    have f := factor (1-m); dsimp only [q] at f; by_contra! no
    have g := mul_nonpos_of_nonneg_of_nonpos (show 0≤1-m-l by linarith only [gap.1,rare])
      (sub_nonpos.mpr no)
    nlinarith only [f,g,sq_pos_of_pos pos]
  have bands a : (0<a ∧ a<1-m ∧ 0<q a) ↔ a∈Ioo 0 l ∨ a∈Ioo h (1-m) := by
    rw [factor]; constructor
    · rintro ⟨p,t,f⟩; rcases mul_pos_iff.mp f with e|e
      · exact Or.inr ⟨by linarith only [e.2],t⟩
      · exact Or.inl ⟨p,by linarith only [e.1]⟩
    · rintro (e|e)
      · exact ⟨e.1,e.2.trans (lh.trans hr),mul_pos_of_neg_of_neg (by linarith only [e.2])
          (by linarith only [e.2,lh])⟩
      · exact ⟨lp.trans (lh.trans e.1),e.2,mul_pos (by linarith only [e.1,lh]) (sub_pos.mpr e.1)⟩
  have convertM a b c (p : 0<a) (pb : 0<b) (pc : 0<c) (mass : a+b+c=1) : M a b c=m ↔ b*c=P a := by
    have x : 0<1-b := by linarith only [mass,p,pc]
    have y : 0<1-c := by linarith only [mass,p,pb]
    dsimp only [M,P]; rw [eq_div_iff (show m+2*a≠0 by positivity)]
    have sc : c=1-a-b := by linarith only [mass]
    subst c; field_simp [x.ne',y.ne']; constructor <;> intro h <;> linear_combination -h
  have disc a (p : 0<a) : ((1-a)^2-4*P a)*(m+2*a)=(1+a)*q a := by
    dsimp only [P,q]; field_simp [(show 0<m+2*a by positivity).ne']; ring
  have cond a b c (f : fit a b c) : (0<a ∧ a<1-m ∧ 0<q a) ∧ b=B a ∧ c=1-a-B a := by
    obtain ⟨p,pb,bc,mass,eq⟩ := f; have pc := pb.trans bc
    have prod := (convertM _ _ _ p pb pc mass).mp eq
    have den : 0<m+2*a := by positivity
    have dpos : 0<P a := prod ▸ mul_pos pb pc
    have t : a<1-m := by
      have n := (div_pos_iff_of_pos_right den).mp dpos; by_contra! no
      exact n.not_ge (mul_nonpos_of_nonneg_of_nonpos p.le (by linarith only [no]))
    have diff : (1-a)^2-4*P a=(c-b)^2 := by rw [←prod,show 1-a=b+c by linarith only [mass]]; ring
    have sg := disc a p; rw [diff] at sg
    have good : 0<q a := by
      by_contra! no
      nlinarith only [sg,mul_pos (sq_pos_of_pos (sub_pos.mpr bc)) den,
                                mul_nonpos_of_nonneg_of_nonpos (by linarith only [p] : 0≤1+a) no]
    have lb : b=B a := by
      dsimp only [B]; rw [diff,sqrt_sq (sub_nonneg.mpr bc.le)]; linarith only [mass]
    exact ⟨⟨p,t,good⟩,lb,by linarith only [lb,mass]⟩
  refine ⟨lp,gap.1,gap.2,hr,fun a => ⟨⟨?_,?_⟩,fun b c f => (cond a b c f).2⟩⟩
  · rintro ⟨b,c,f⟩; exact (bands a).mp (cond a b c f).1
  · intro e; obtain ⟨p,t,good⟩ := (bands a).mpr e
    have den : 0<m+2*a := by positivity
    have hP : 0<P a := div_pos (mul_pos p (by linarith only [t])) den
    have eq := disc a p; have hp : 0<(1-a)^2-4*P a := by
      by_contra! no; nlinarith only [eq,mul_nonpos_of_nonpos_of_nonneg no den.le,
        mul_pos (show 0<1+a by positivity) good]
    let z := sqrt ((1-a)^2-4*P a); have sz : z^2=(1-a)^2-4*P a := sq_sqrt hp.le
    have pz : 0<z := sqrt_pos.mpr hp; have upper : z<1-a := by
      by_contra! no; have ps : 0≤z+(1-a) := by linarith only [pz,t,pos]
      nlinarith only [sz,hP,mul_nonneg (sub_nonneg.mpr no) ps]
    let b := (1-a-z)/2; let c := (1-a+z)/2
    have pb : 0<b := by dsimp only [b]; linarith only [upper]
    have bc : b<c := by dsimp only [b,c]; linarith only [pz]
    have mass : a+b+c=1 := by dsimp only [b,c]; ring
    refine ⟨b,c,p,pb,bc,mass,(convertM _ _ _ p pb (pb.trans bc) mass).mpr ?_⟩
    dsimp only [b,c]; linear_combination -sz/4

end MathlibExt.Probability
