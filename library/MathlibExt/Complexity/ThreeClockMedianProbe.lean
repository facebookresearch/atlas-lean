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
open Set

/-- **Three exact median survival probabilities identify all three retentions, but two do not.**
Take three independent geometric clocks with retentions $0<a\le b\le c<1$: a clock survives $k$
ticks with probability the $k$th power of its retention. Retain only whether their second
completion is still to come. Read the exact probability of this at ticks one, two and three. The
three sorted retention probabilities are determined, including repeated ones. There is an actual
two-tick ambiguity even if the shortest-retention clock is known. The third tick eliminates the
ambiguity without a fourth reading or any labelled finish time.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses independent finite-coordinate sampling. The
median-clock parameter inverse is proved here. -/
theorem three_clock_median_probe :
    let F := fun (a b c : ℝ) (k : ℕ) => (a*b)^k+(a*c)^k+(b*c)^k-2*(a*b*c)^k
    let ok := fun a b c : ℝ => 0<a ∧ a≤b ∧ b≤c ∧ c<1
    (∀ a b c A B C : ℝ,ok a b c → ok A B C → F a b c 1=F A B C 1 →
      F a b c 2=F A B C 2 → F a b c 3=F A B C 3 → a=A ∧ b=B ∧ c=C) ∧
      ∃ b c B C : ℝ,ok (1/2) b c ∧ ok (1/2) B C ∧ b≠B ∧
        F (1/2) b c 1=F (1/2) B C 1 ∧ F (1/2) b c 2=F (1/2) B C 2 := by
  intro F ok; constructor
  · intro a b c A B C abc ABC f g h
    let m := F a b c 1; let d := (m^2-F a b c 2)/2
    let r := a*b*c; let s := A*B*C
    have ident x y z (ad : ok x y z) (eq1 : m=F x y z 1) (eq2 : F a b c 2=F x y z 2) :
        let t := x*y*z
        F x y z 3=m^3-3*m*d-6*d*t+3*(1-m)*t^2 ∧ 0<(1-m)*t-d ∧
          d=t*(x+y+z)-2*m*t-t^2 ∧ m+2*t=x*y+x*z+y*z := by
      intro t; rw [show d=(F x y z 1^2-F x y z 2)/2 by dsimp only [d]; rw [eq1,eq2],eq1]
      dsimp only [F,t]; refine ⟨by ring,?_,by ring,by ring⟩
      have pos := mul_pos (mul_pos ad.1 (ad.1.trans_le ad.2.1))
        ((ad.1.trans_le ad.2.1).trans_le ad.2.2.1)
      have gap := mul_pos (mul_pos (sub_pos.mpr (ad.2.1.trans_lt (ad.2.2.1.trans_lt ad.2.2.2)))
        (sub_pos.mpr (ad.2.2.1.trans_lt ad.2.2.2))) (sub_pos.mpr ad.2.2.2)
      nlinarith only [mul_pos pos gap]
    have i := ident a b c abc rfl rfl; have j := ident A B C ABC f g
    change _=m^3-3*m*d-6*d*r+3*(1-m)*r^2 ∧ 0<(1-m)*r-d ∧
      d=r*(a+b+c)-2*m*r-r^2 ∧ m+2*r=a*b+a*c+b*c at i
    change _=m^3-3*m*d-6*d*s+3*(1-m)*s^2 ∧ 0<(1-m)*s-d ∧
      d=s*(A+B+C)-2*m*s-s^2 ∧ m+2*s=A*B+A*C+B*C at j
    have factor : (r-s)*(3*((1-m)*r-d+(1-m)*s-d))=0 := by linear_combination h-i.1+j.1
    have rs := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
      (show 0<3*((1-m)*r-d+(1-m)*s-d) by linarith only [i.2.1,j.2.1]).ne')
    rw [←rs] at j
    have rp : 0<r := mul_pos (mul_pos abc.1 (abc.1.trans_le abc.2.1))
      ((abc.1.trans_le abc.2.1).trans_le abc.2.2.1)
    have sums : a+b+c=A+B+C := mul_left_cancel₀ rp.ne' (by linarith only [i.2.2.1,j.2.2.1])
    have pairs : a*b+a*c+b*c=A*B+A*C+B*C := i.2.2.2.symm.trans j.2.2.2
    change a*b*c=A*B*C at rs
    have roots x : (x-a)*(x-b)*(x-c)=(x-A)*(x-B)*(x-C) := by
      linear_combination -x^2*sums+x*pairs-rs
    have first (x X Y Z : ℝ) (sort : X≤Y ∧ Y≤Z) (hit : (x-X)*(x-Y)*(x-Z)=0) : X≤x := by
      rcases mul_eq_zero.mp hit with h|h
      · rcases mul_eq_zero.mp h with h|h <;> linarith [sort.1]
      · linarith [sort.1,sort.2]
    have ax := first a A B C ⟨ABC.2.1,ABC.2.2.1⟩ (by rw [←roots]; ring)
    have xa := first A a b c ⟨abc.2.1,abc.2.2.1⟩ (by rw [roots]; ring)
    obtain rfl := le_antisymm xa ax
    have yz : b*c=B*C := mul_left_cancel₀ abc.1.ne' (by linarith only [rs])
    have m2 : b+c=B+C := by linarith only [sums]
    have bc : (b-B)*(b-C)=0 := by linear_combination b*m2-yz
    rcases mul_eq_zero.mp bc with y|y <;> refine ⟨rfl,?_,?_⟩ <;>
      linarith only [y,m2,abc.2.2.1,ABC.2.2.1]
  · exact ⟨4/7,6/7,5/7,5/7,by norm_num [ok],by norm_num [ok],by norm_num,
      by norm_num [F],by norm_num [F]⟩

end MathlibExt.Probability
