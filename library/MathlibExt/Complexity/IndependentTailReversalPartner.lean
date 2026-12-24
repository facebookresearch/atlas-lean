/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Two separately normalized score tails hide one partner contrast at a known reversal rate.**
Sum two iid scores with positive masses on $0,1,2$. Reverse the whole sum about two with
known probability
$(1-r)/2$, where $0<r<1$. Discard the central bin, normalizing the two remaining two-bin
tails separately. Orient the heavier endpoint first and let $0<x<1$ be the difference of
the endpoint masses divided by their sum. Let $L,R$ be the respective outer-to-inner bin
ratios. Writing $b>0$ for middle mass divided by total endpoint mass, the contrast
$(L-R)/(L+R)$ is independent of $b$. For every $x$ there
is one partner $y$ in the open unit interval, possibly $x$ itself. At the same calibration
a contrast $z$ fits this statistic exactly when $z=x$ or $z=y$. Put $c=1-2r^2$. The
partner is the unique positive solution of $(1+cx^2)y^2+(1+c)xy=1-x^2$. It coincides
with $x$ exactly when $(3+c)x^2+cx^4=1$. A second distinct known $r$ in the same range
separates every distinct partner. The regression uses both original bin ratios, not only
the derived contrast, on two different positive integer score laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The two-tail contrast ambiguity and change-of-calibration test are derived here. -/
theorem independent_tail_reversal_partner (x r R : ℝ) (px : x ∈ Ioo (0 : ℝ) 1)
    (pr : r ∈ Ioo (0 : ℝ) 1) (pR : R ∈ Ioo (0 : ℝ) 1) (ne : r ≠ R) :
    let c := fun r : ℝ => 1-2*r^2
    let funval := fun r z : ℝ => r*z*(1-z^2)/(1+c r*z^2)
    let test := fun r z y : ℝ => (1+c r*z^2)*y^2+(1+c r)*z*y
    (∀ z ∈ Ioo (0 : ℝ) 1,∀ b>0,
      let L := (1+z^2+2*r*z)/(4*b*(1+r*z)); let D := (1+z^2-2*r*z)/(4*b*(1-r*z))
      (L-D)/(L+D)=funval r z) ∧
      ∃ y ∈ Ioo (0 : ℝ) 1,(∀ z ∈ Ioo (0 : ℝ) 1,funval r z=funval r x ↔ z=x ∨ z=y) ∧
        (∀ z ∈ Ioo (0 : ℝ) 1,test r x z=1-x^2 ↔ z=y) ∧
        (y=x ↔ (3+c r)*x^2+c r*x^4=1) ∧
        (∀ z ∈ Ioo (0 : ℝ) 1,funval r z=funval r x → (funval R z=funval R x ↔ z=x)) := by
  intro c funval test
  have cap (s : ℝ) (g : s ∈ Ioo (0:ℝ) 1) : 0<1+c s := by
    dsimp only [c]; nlinarith only [mul_pos (sub_pos.mpr g.2) (add_pos zero_lt_one g.1)]
  have den (s z : ℝ) (g : s ∈ Ioo (0:ℝ) 1) (h : z ∈ Ioo (0:ℝ) 1) : 0<1+c s*z^2 := by
    nlinarith only [mul_pos (cap s g) (sq_pos_of_pos h.1),
      mul_pos (sub_pos.mpr h.2) (add_pos zero_lt_one h.1)]
  have eqv s (g : s ∈ Ioo (0:ℝ) 1) z (h : z ∈ Ioo (0:ℝ) 1) :
      funval s z=funval s x ↔ z=x ∨ test s x z=1-x^2 := by
    dsimp only [funval]; rw [div_eq_div_iff (den _ _ g h).ne' (den _ _ g px).ne']
    have f : s*z*(1-z^2)*(1+c s*x^2)-s*x*(1-x^2)*(1+c s*z^2)=
        s*(z-x)*(1-x^2-test s x z) := by dsimp only [test]; ring
    constructor
    · intro e; rw [e,sub_self,eq_comm,mul_eq_zero] at f
      rcases f with a|b; · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left g.1.ne'))
      exact Or.inr (sub_eq_zero.mp b).symm
    · rintro (rfl|a); · rfl
      rw [a,sub_self,mul_zero] at f; exact sub_eq_zero.mp f
  constructor
  · intro z hz b pb L D
    have lo : 0<1-r*z :=
      sub_pos.mpr ((mul_lt_mul_of_pos_left hz.2 pr.1).trans_le (by simpa using pr.2.le))
    have hi : 0<1+r*z := by positivity [pr.1,hz.1]
    have dl : L*(4*b*(1+r*z))=1+z^2+2*r*z := div_mul_cancel₀ _ (by positivity)
    have dr : D*(4*b*(1-r*z))=1+z^2-2*r*z := div_mul_cancel₀ _ (by positivity)
    have dd : 0<1+z^2-2*r*z := by
      nlinarith only [sq_nonneg (z-r),mul_pos (sub_pos.mpr pr.2) (add_pos zero_lt_one pr.1)]
    have total : 0<L+D := add_pos (div_pos (by positivity [pr.1,hz.1]) (by positivity))
      (div_pos dd (by positivity))
    dsimp only [funval]; apply (div_eq_div_iff total.ne' (den _ _ pr hz).ne').mpr
    dsimp only [c]
    apply mul_left_cancel₀ (show 4*b≠0 by positivity)
    linear_combination (1-2*r*z+z^2)*dl-(1+2*r*z+z^2)*dr
  · have mono : StrictMonoOn (test r x) (Icc 0 1) := by
      intro i hi j hj lt; dsimp only [test]
      have inc := mul_pos (mul_pos (cap r pr) px.1) (sub_pos.mpr lt)
      have a := mul_nonneg (den _ _ pr px).le (sub_nonneg.mpr (pow_le_pow_left₀ hi.1 lt.le 2))
      nlinarith only [inc,a]
    have left : test r x 0<1-x^2 := by
      dsimp only [test]; nlinarith only [mul_pos (sub_pos.mpr px.2) (add_pos zero_lt_one px.1)]
    have right : 1-x^2<test r x 1 := by
      dsimp only [test]; nlinarith only [mul_pos (cap r pr) (add_pos px.1 (sq_pos_of_pos px.1))]
    obtain ⟨y,hy,eq⟩ := intermediate_value_Icc (f:=test r x) (by norm_num : (0:ℝ)≤1)
      (by dsimp only [test]; fun_prop) ⟨left.le,right.le⟩
    have inside : y ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (by rintro rfl; exact left.ne eq),
      lt_of_le_of_ne hy.2 (by rintro rfl; exact right.ne eq.symm)⟩
    have root z (pz : z ∈ Ioo (0:ℝ) 1) : test r x z=1-x^2 ↔ z=y :=
      ⟨fun e => mono.injOn ⟨pz.1.le,pz.2.le⟩ hy (e.trans eq.symm),fun e => e ▸ eq⟩
    refine ⟨y,inside,fun z h => (eqv r pr z h).trans (or_congr_right (root z h)),root,?_,?_⟩
    · rw [eq_comm,←root x px]; dsimp only [test]; constructor <;> intro h <;> linear_combination h
    · intro z hz e; constructor; swap; · rintro rfl; rfl
      intro g; by_contra bad; have f := ((eqv r pr z hz).mp e).resolve_left bad
      have h := ((eqv R pR z hz).mp g).resolve_left bad
      have d : c r=c R := by
        apply mul_right_cancel₀ (show 0<x^2*z^2+x*z by positivity [px.1,hz.1]).ne'
        dsimp only [test] at f h; linear_combination f-h
      dsimp only [c] at d; have sq : r^2=R^2 := by linear_combination -d/2
      exact ne ((pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn pr.1.le pR.1.le sq)

end MathlibExt.Probability
