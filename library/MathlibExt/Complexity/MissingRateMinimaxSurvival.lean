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
open Real Set Finset
open scoped BigOperators

/-- **A missing exponential rate has a unique minimax survival-mixture substitute.**
Approximate the survival curve of rate two by a finite probability mixture of other
positive integer rates. In the exposure coordinate $x=\exp(-t)$ the target is $x^2$.
Over the entire unit interval the optimal uniform error is $\sqrt3/54$. Its unique
rate histogram gives one third to rate one and two thirds to rate three: allowing
arbitrarily high integer rates does not improve the approximation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses finite probability laws. The uniform
survival-curve approximation with a missing integer rate is proved here. -/
theorem missing_rate_minimax_survival {I : Type*} [Fintype I] (w : I → ℝ) (k : I → ℕ)
    (pw : ∀ i, 0 < w i) (unit : ∑ i, w i = 1) (allowed : ∀ i, 0 < k i ∧ k i ≠ 2) :
    let F := fun x : ℝ => ∑ i,w i*x^(k i)
    let B := fun x : ℝ => x/3+2*x^3/3
    let d := sqrt 3/54
    (∀ x∈Icc (0:ℝ) 1,|B x-x^2|≤d) ∧
      (∀ e : ℝ,(∀ x∈Icc (0:ℝ) 1,|F x-x^2|≤e) → d≤e) ∧
      ((∀ x∈Icc (0:ℝ) 1,|F x-x^2|≤d) ↔
      (∀ i,k i=1 ∨ k i=3) ∧ (∑ i,if k i=1 then w i else 0)=1/3) := by
  classical
  intro F B d; let s := sqrt 3; have ps : 0<s := sqrt_pos.mpr (by norm_num)
  have ss : s^2=3 := sq_sqrt (by norm_num)
  let l := (3-s)/6; let h := (3+s)/6
  have pl : 0<l := by dsimp only [l]; nlinarith only [ps,ss,sq_nonneg (s-3)]
  have ph : h<1 := by dsimp only [h]; nlinarith only [ps,ss,sq_nonneg (s-3)]
  have lh : l<h := by dsimp only [l,h]; linarith only [ps]
  have sum : l+h=1 := by dsimp only [l,h]; ring
  have prod : l*h=1/6 := by dsimp only [l,h]; linear_combination -ss/36
  have touch : B l-l^2=d ∧ B h-h^2= -d := by
    dsimp only [B,l,h,d,s] at *; constructor <;>
      nlinarith only [ss,congrArg (fun z : ℝ => z*sqrt 3) ss]
  have best x (hx : x∈Icc (0:ℝ) 1) : |B x-x^2|≤d := by
    have critical : 2*l^2-2*l+1/3=0 := by dsimp only [l]; linear_combination ss/18
    have lsmall : l<1/4 := by dsimp only [l]; nlinarith only [ss,ps,sq_nonneg (s-3/2)]
    have top z (hz : z∈Icc (0:ℝ) 1) : B z-z^2≤d := by
      have pol : d-(B z-z^2)=(z-l)^2*(1-4*l/3-2*z/3) := by
        rw [←touch.1]; dsimp only [B]; linear_combination (l-z)*critical
      nlinarith only [pol,mul_nonneg (sq_nonneg (z-l)) (show 0≤1-4*l/3-2*z/3 by linarith only
          [lsmall,hz.2])]
    have opp := top (1-x) ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1]⟩
    rw [abs_le]; refine ⟨?_,top x hx⟩; dsimp only [B] at opp ⊢; linarith only [opp]
  let A := 1+h; let C := 1+l; let V := fun n : ℕ => A*l^n-C*h^n
  have pA : 0<A := by dsimp only [A]; linarith only [pl,lh]
  have pC : 0<C := by dsimp only [C]; positivity
  have tie : V 1=V 3 := by dsimp only [V,A,C]; rw [show h=1-l by linarith only [sum]]; ring
  have incr n (hn : 2≤n) : V n<V (n+1) := by
    have n' : ∃ m,n=m+2 := ⟨n-2,by omega⟩; obtain ⟨m,rfl⟩ := n'
    have step : A*l^2*(1-l)<C*h^2*(1-h) := by
      dsimp only [A,C]; rw [show 1-l=h by linarith only [sum],show 1-h=l by linarith only [sum]]
      nlinarith only [mul_pos (mul_pos pl (pl.trans lh)) (sub_pos.mpr lh)]
    have weak := pow_le_pow_left₀ pl.le lh.le m
    have cmp := mul_lt_mul_of_pos_right step (pow_pos pl m)
    have hd : 0≤C*h^2*(1-h) := by positivity
    have grow := mul_le_mul_of_nonneg_left weak hd
    dsimp only [V]; rw [pow_succ l (m+2),pow_succ h (m+2),pow_add l m 2,pow_add h m 2]
    nlinarith only [cmp,grow]
  have opt i : V 1≤V (k i) ∧ (V 1=V (k i) ↔ k i=1 ∨ k i=3) := by
    rcases (allowed i) with ⟨p,ne⟩; by_cases eq : k i=1
    · simp [eq]
    · have le : 3≤k i := by omega
      have rise : StrictMono (fun n : ℕ => V (n+3)) := by
        apply strictMono_nat_of_lt_succ; intro n; exact incr (n+3) (by omega)
      by_cases e : k i=3
      · simp [e,tie]
      · have gt : 0<k i-3 := by omega
        have rel := rise gt; simp only [zero_add,Nat.sub_add_cancel le] at rel
        exact ⟨tie ▸ rel.le,by simp [eq,e,tie,rel.ne]⟩
  let J := fun f : ℝ→ℝ => A*f l-C*f h
  have obs : J F=∑ i,w i*V (k i) := by
    dsimp only [J,F,V]; rw [mul_sum,mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have jB : J B=V 1 := by dsimp only [V] at tie; dsimp only [J,B,V]; linear_combination -(2/3)*tie
  have lower : V 1≤J F := by
    rw [obs,←one_mul (V 1),←unit,Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (opt i).1 (pw i).le
  have model (support : ∀ i,k i=1 ∨ k i=3) : ∀ x : ℝ,F x=(∑ i,
      if k i=1 then w i else 0)*x+(1-(∑ i,if k i=1 then w i else 0))*x^3 := by
    intro x
    have e i : w i*x^(k i)=(if k i=1 then w i else 0)*x+(w i-(if k i=1 then w i else 0))*x^3 := by
      rcases support i with z|z <;> simp [z]
    dsimp only [F]; simp_rw [e]; rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,unit]
  refine ⟨best,?_,?_⟩
  · intro e safe; by_contra! small
    have a := (abs_le.mp (safe l ⟨pl.le,(lh.trans ph).le⟩)).2
    have b := (abs_le.mp (safe h ⟨(pl.trans lh).le,ph.le⟩)).1
    have lt : F l<B l := by linarith only [a,small,touch.1]
    have gt : B h<F h := by linarith only [b,small,touch.2]
    rw [←jB] at lower; dsimp only [J] at lower
    linarith only [lower,mul_lt_mul_of_pos_left lt pA,mul_lt_mul_of_pos_left gt pC]
  constructor
  · intro safe; have el := (abs_le.mp (safe l ⟨pl.le,(lh.trans ph).le⟩)).2
    have eh := (abs_le.mp (safe h ⟨(pl.trans lh).le,ph.le⟩)).1
    have a : F l≤B l := by linarith only [touch.1,el]
    have b : B h≤F h := by linarith only [touch.2,eh]
    have eq : V 1=J F := by
      apply le_antisymm lower; rw [←jB]; dsimp only [J]
      linarith only [mul_le_mul_of_nonneg_left a pA.le,mul_le_mul_of_nonneg_left b pC.le]
    have eqsum : ∑ i,w i*(V (k i)-V 1)=0 := by
      simp_rw [mul_sub]; rw [sum_sub_distrib,←obs,←sum_mul,unit,one_mul,eq,sub_self]
    have supp i : k i=1 ∨ k i=3 := by
      apply (opt i).2.mp; have le := single_le_sum (f := fun j => w j*(V (k j)-V 1))
        (fun j _ => mul_nonneg (pw j).le (sub_nonneg.mpr (opt j).1)) (mem_univ i)
      rw [eqsum] at le
      exact le_antisymm (opt i).1 (by linarith only [nonpos_of_mul_nonpos_right le (pw i)])
    refine ⟨supp,?_⟩; have left : F l=B l := by
      by_contra! ne; have strict := mul_lt_mul_of_pos_left (lt_of_le_of_ne a ne) pA
      rw [←jB] at eq
      dsimp only [J] at eq; nlinarith only [eq,strict,mul_le_mul_of_nonneg_left b pC.le]
    rw [model supp] at left; dsimp only [B] at left
    have lt : l^3<l := by
      nlinarith only [mul_pos pl (mul_pos (sub_pos.mpr (lh.trans ph)) (show 0<1+l
          by linarith only [pl]))]
    apply mul_right_cancel₀ (sub_pos.mpr lt).ne'
    linear_combination left
  · rintro ⟨support,mass⟩ x hx; rw [model support,mass]
    have e : (1/3:ℝ)*x+(1-1/3)*x^3=B x := by dsimp [B]; ring
    rw [e]; exact best x hx

end MathlibExt.Probability
