/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem threeZeros (a b c x y z : ℝ) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (f : a * x ^ 2 + b * x + c = 0) (g : a * y ^ 2 + b * y + c = 0)
    (h : a * z ^ 2 + b * z + c = 0) : a=0 ∧ b=0 ∧ c=0 := by
  have first : a*(x+y)+b=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr xy)
    linear_combination f-g
  have last : a*(y+z)+b=0 := by apply mul_right_cancel₀ (sub_ne_zero.mpr yz); linear_combination g-h
  have aa : a=0 := by apply mul_right_cancel₀ (sub_ne_zero.mpr xz); linear_combination first-last
  rw [aa,zero_mul,zero_add] at first; rw [aa,first] at f; exact ⟨aa,first,by linarith only [f]⟩

/-- **Three approval levels reveal reused inspections without observing any pass rate.**
For each proposed name a fresh inspection approves with probability $q_i$ strictly between
zero and one. In a multiple-inspection batch either all answers copy one inspection with
probability $r$ in $[0,1)$ or all are independent. Compare name histograms after one approval,
a unanimous pair, and a majority of three. The proposal law is positive and the same in
all arms. Divide the last two named histograms by the first, allowing a separate unknown
positive multiplier on each ratio profile because every total pass rate was erased. If
three reference names have pairwise distinct approval probabilities, the profiles identify $r$ and
every $q_i$. Two distinct approval levels need not suffice even with strictly interior
probabilities and the full three named histograms; the regression realizes that ambiguity.
The algebra even permits arbitrary real approval levels in the two candidate profiles.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The unnormalized inspection-profile calibration is derived here. -/
theorem reused_inspection_majority_profiles {I : Type*} (q Q : I → ℝ) (r R : ℝ)
    (pr : r ∈ Ico (0 : ℝ) 1) (pR : R ∈ Ico (0 : ℝ) 1) (i j k : I)
    (sep : q i ≠ q j ∧ q j ≠ q k ∧ q i ≠ q k) :
    let pair := fun q r : ℝ => r+(1-r)*q
    let maj := fun q r : ℝ => r+(1-r)*(3*q-2*q^2)
    ((∃ t>0,∀ l,pair (Q l) R=t*pair (q l) r) ∧ (∃ s>0,∀ l,maj (Q l) R=s*maj (q l) r)) ↔
      r=R ∧ q=Q := by
  intro pair maj; constructor
  · rintro ⟨⟨t,pt,f⟩,s,_,g⟩; let v := fun l => pair (q l) r
    let c := s*(1-R)/(1-r); have ce : c*(1-r)=s*(1-R) := div_mul_cancel₀ _ (sub_pos.mpr pr.2).ne'
    let poly := fun r v : ℝ => -2*v^2+(3+r)*v-2*r
    have id p z : poly z (pair p z)=(1-z)*maj p z := by dsimp only [poly,pair,maj]; ring
    have eq l : poly R (t*v l)=c*poly r (v l) := by
      dsimp only [v]; rw [←f,id,id,g]; linear_combination -(maj (q l) r)*ce
    let a := 2*(c-t^2); let b := t*(3+R)-c*(3+r); let d := 2*(c*r-R)
    have root l : a*(v l)^2+b*v l+d=0 := by
      dsimp only [a,b,d]; have e := eq l; dsimp only [poly] at e; linear_combination e
    have distinct m n (ne : q m≠q n) : v m≠v n := by
      intro e; apply ne; dsimp only [v,pair] at e
      apply mul_left_cancel₀ (sub_pos.mpr pr.2).ne'; linear_combination e
    obtain ⟨aa,bb,dd⟩ := threeZeros a b d _ _ _ (distinct _ _ sep.1) (distinct _ _ sep.2.1)
      (distinct _ _ sep.2.2) (root i) (root j) (root k)
    dsimp only [a,b,d] at aa bb dd; have sq : c=t^2 := by linarith only [aa]
    rw [sq] at bb dd
    have other : R=t^2*r := by linarith only [dd]
    have linear : 3+R=t*(3+r) := by apply mul_left_cancel₀ pt.ne'; linear_combination bb
    have fact : (t-1)*(t*r-3)=0 := by linear_combination linear-other
    have unit : t=1 := by
      rcases mul_eq_zero.mp fact with e|e; · exact sub_eq_zero.mp e
      have tt : t*r=3 := sub_eq_zero.mp e
      have small := mul_lt_mul_of_pos_left pr.2 pt
      have big : 3<t := by linarith only [small,tt]
      nlinarith only [pR.2,other,big,show t*(t*r)=t*3 by rw [tt]]
    rw [unit] at other; have same : R=r := by simpa using other
    refine ⟨same.symm,funext fun l => ?_⟩; have e := f l; dsimp only [pair] at e
    rw [unit,one_mul,same] at e
    apply mul_left_cancel₀ (sub_pos.mpr pr.2).ne'; linear_combination -e
  · rintro ⟨rfl,rfl⟩; exact ⟨⟨1,zero_lt_one,fun _ => (one_mul _).symm⟩,
      1,zero_lt_one,fun _ => (one_mul _).symm⟩

end MathlibExt.Probability
