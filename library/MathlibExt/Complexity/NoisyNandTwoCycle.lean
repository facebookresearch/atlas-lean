/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two-cycle bifurcation of a binary NAND tree with one-sided gate noise.**
Each node applies NAND to independent, identically distributed child bits with
probability $a\in(0,1]$, independently of the child bits, otherwise returning true.
Its output-bias map $F(x)=1-ax^2$
has exactly one fixed point in $[0,1]$. Its linearized gain there exceeds one precisely
when $a>3/4$. Exactly in that regime a pair $x<y$ in the unit interval satisfies
$F(x)=y$ and $F(y)=x$. The pair is unique, with coordinates $(1\mp\sqrt{4a-3})/(2a)$,
and its two-step gain is $4(1-a)$, strictly below one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.40(a), p. 242, asks about recursive binary NAND and its
even-depth relation to iterated Tribes. The bifurcation and cycle multipliers with one-sided
noise are proved here. -/
theorem noisy_nand_two_cycle (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) :
    let F := fun x : ℝ => 1-a*x^2
    let c := (sqrt (1+4*a)-1)/(2*a)
    let lo := (1-sqrt (4*a-3))/(2*a)
    let hi := (1+sqrt (4*a-3))/(2*a)
    let cycle := fun x y => x∈Icc (0:ℝ) 1 ∧ y∈Icc (0:ℝ) 1 ∧ x<y ∧ F x=y ∧ F y=x
    c∈Icc (0:ℝ) 1 ∧ (∀ x∈Icc (0:ℝ) 1,F x=x ↔ x=c) ∧ (1<2*a*c ↔ 3/4<a) ∧
      ((∃ x y,cycle x y) ↔ 3/4<a) ∧ (3/4<a → cycle lo hi ∧
        (2*a*lo)*(2*a*hi)=4*(1-a) ∧ 4*(1-a)<1 ∧ ∀ x y,cycle x y → x=lo ∧ y=hi) := by
  intro F c lo hi cycle
  let s := sqrt (1+4*a)
  have den : 0<2*a := mul_pos two_pos ha.1
  have ss : s^2=1+4*a := sq_sqrt (by linarith only [ha.1])
  have ps : 0≤s := sqrt_nonneg _
  have sc : c*(2*a)=s-1 := div_mul_cancel₀ _ den.ne'
  have pc : 0<c := div_pos (sub_pos.mpr (by nlinarith only [ss,ps,ha.1])) den
  have fix : F c=c := by
    dsimp only [F]; apply mul_right_cancel₀ den.ne'
    nlinarith only [ss,sc,congrArg (fun x : ℝ => x^2) sc]
  have uc : c≤1 := by change 1-a*c^2=c at fix; linarith only [fix,mul_nonneg ha.1.le (sq_nonneg c)]
  have uniq x (hx : x∈Icc (0:ℝ) 1) : F x=x ↔ x=c := by
    constructor
    · intro e; have fac : (x-c)*(1+a*(x+c))=0 := by dsimp only [F] at e fix; nlinarith only [e,fix]
      have positive := mul_nonneg ha.1.le (add_nonneg hx.1 pc.le)
      exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (by linarith only [positive]))
    · rintro rfl; exact fix
  have gain : 1<2*a*c ↔ 3/4<a := by constructor <;> intro h <;> nlinarith only [h,ss,ps,sc]
  have inv x y (cy : cycle x y) : 3/4<a ∧ x=lo ∧ y=hi := by
    obtain ⟨_,_,xy,e,f⟩ := cy; dsimp only [F] at e f
    have fac : (x-y)*(a*(x+y)-1)=0 := by nlinarith only [e,f]
    have sum := sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr xy.ne))
    have z : (a*(y-x))^2=4*a-3 := by
      nlinarith only [congrArg (fun z : ℝ => z^2) sum,congrArg (fun z : ℝ => a*z) e,
        congrArg (fun z : ℝ => a*z) f,sum]
    have pos := mul_pos ha.1 (sub_pos.mpr xy)
    have root : sqrt (4*a-3)=a*(y-x) := by rw [←z,sqrt_sq pos.le]
    refine ⟨by nlinarith only [z,sq_pos_of_pos pos],?_,?_⟩
    · apply (eq_div_iff den.ne').mpr; rw [root]; linarith only [sum]
    · apply (eq_div_iff den.ne').mpr; rw [root]; linarith only [sum]
  have two (h : 3/4<a) : cycle lo hi ∧ (2*a*lo)*(2*a*hi)=4*(1-a) := by
    let z := sqrt (4*a-3); have pz : 0<z := sqrt_pos.mpr (by linarith only [h])
    have zz : z^2=4*a-3 := sq_sqrt (by linarith only [h])
    have l : lo*(2*a)=1-z := div_mul_cancel₀ _ den.ne'
    have u : hi*(2*a)=1+z := div_mul_cancel₀ _ den.ne'
    have q : lo<hi := (div_lt_div_iff_of_pos_right den).mpr (by linarith only [pz])
    have left : F lo=hi := by
      dsimp only [F]; apply mul_right_cancel₀ den.ne'
      nlinarith only [zz,l,u,congrArg (fun x : ℝ => x^2) l]
    have right : F hi=lo := by
      dsimp only [F]; apply mul_right_cancel₀ den.ne'
      nlinarith only [zz,l,u,congrArg (fun x : ℝ => x^2) u]
    have nl : 0≤lo := div_nonneg (sub_nonneg.mpr (by nlinarith only [zz,pz,ha.2])) den.le
    have uh : hi≤1 := by
      dsimp only [F] at left; linarith only [left,mul_nonneg ha.1.le (sq_nonneg lo)]
    refine ⟨⟨⟨nl,q.le.trans uh⟩,⟨nl.trans q.le,uh⟩,q,left,right⟩,?_⟩
    rw [mul_comm (2*a) lo,mul_comm (2*a) hi,l,u]; nlinarith only [zz]
  exact ⟨⟨pc.le,uc⟩,uniq,gain,⟨fun ⟨x,y,cy⟩ => (inv x y cy).1,fun h => ⟨lo,hi,(two h).1⟩⟩,
    fun h => ⟨(two h).1,(two h).2,by linarith only [h],fun x y cy => (inv x y cy).2⟩⟩

end MathlibExt.Probability
