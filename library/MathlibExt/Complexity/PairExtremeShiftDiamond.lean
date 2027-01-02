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

/-- **Commuting shifts pay a sharp local error at a cut of mass one half.**
The CDFs for the maximum and minimum of two iid observations transform a cut mass by
squaring and by taking one minus the squared complement. A proposed translation for
each transform assigns two intermediate readings and one common final reading. At a
cut $x$ with $F(x)=1/2$ the four edge errors have the following exact minimax price.
The attaining readings are local; the inequality also holds for a full translated threshold
curve $F$ with such a cut.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.2, p. 44, introduces the Boolean AND and OR rules. The
minimax obstruction to approximating pair extrema by translations is proved here. -/
theorem pair_extreme_shift_diamond :
    let L := fun p : ℝ => p^2; let U := fun p : ℝ => 1-(1-p)^2
    let e := (5-sqrt 24)/4
    let ok := fun u v w t : ℝ => |u-L (1/2)|≤t ∧ |v-U (1/2)|≤t ∧
      |w-U u|≤t ∧ |w-L v|≤t
    0<e ∧ ok (1/4+e) (3/4-e) (1/2) e ∧
      (∀ u v w t : ℝ,u∈Icc (0:ℝ) 1 → v∈Icc (0:ℝ) 1 → ok u v w t → e≤t) ∧
      ∀ (F : ℝ → ℝ) (a b x t : ℝ), (∀ y,F y∈Icc (0:ℝ) 1) → F x=1/2 →
        (∀ y,|F (y+a)-L (F y)|≤t) → (∀ y,|F (y+b)-U (F y)|≤t) → e≤t := by
  intro L U e ok
  have sq := sq_sqrt (by norm_num : (0:ℝ)≤24); have pr := sqrt_nonneg (24:ℝ)
  have pe : 0<e := by dsimp only [e]; nlinarith only [sq,pr,sq_nonneg (sqrt 24-5)]
  have sm : e<1/4 := by dsimp only [e]; nlinarith only [sq,pr,sq_nonneg (sqrt 24-4)]
  have root : 2*e^2-5*e+1/8=0 := by dsimp only [e]; linear_combination sq/8
  have bound u v w t (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (h : ok u v w t) : e≤t := by
    obtain ⟨p,q,l,r⟩ := h; dsimp only [U,L] at p q l r
    rw [abs_le] at p q l r
    by_contra! le
    have t0 : 0≤t := by linarith only [p.1,p.2]
    have u' : u≤1/4+t := by linarith only [p.2]
    have v' : 3/4-t≤v := by linarith only [q.1]
    have lu := mul_self_le_mul_self (show 0≤3/4-t by linarith only [le,sm]) v'
    have ru := mul_self_le_mul_self (show 0≤3/4-t by linarith only [le,sm])
      (show 3/4-t≤1-u by linarith only [u'])
    have poly : 2*t^2-5*t+1/8≤0 := by nlinarith only [lu,ru,l.2,r.1]
    nlinarith only [poly,root,mul_pos (sub_pos.mpr le) (show 0<5-2*(e+t) by linarith only [le,sm])]
  refine ⟨pe,?_,bound,?_⟩
  · dsimp only [ok,L,U]; repeat' apply And.intro
    all_goals rw [abs_le]; constructor <;> nlinarith only [root,pe]
  · intro F a b x t range mid ha hb
    apply bound (F (x+a)) (F (x+b)) (F (x+a+b)) t (range _) (range _)
    refine ⟨mid ▸ ha x,mid ▸ hb x,hb (x+a),?_⟩; simpa only [add_right_comm x a b] using ha (x+b)

end MathlibExt.Probability
