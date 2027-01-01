/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory intervalIntegral

/-- **A tagged periodic wait has a second fit on exactly one reliability-gap curve.**
Two checks repeat once per turn, succeeding with chances $p,q$, with $0<q<p<1$. Start at a uniform
phase independent of all trials, which are mutually independent across checks and turns, and stop
on the first success. The forward separation from the second check to the first is $r\in(0,1/2)$.
Observe full-turn survival, the first and third moments of one minus twice the fractional wait,
and the probability that the first named check is the one that stops the wait. For a candidate gap
$0<d<1$, write $s=\min(d,1-d)$ and $k=pq/(p+q-pq)$. The folded wait density is one plus $k$ on the
first $s$ part of the turn, one minus $k$ on the last $s$ part, and one in between. These readings
identify the named parameters except when $p-q=pq(1-2r)$. Precisely then the swapped reliabilities
with reflected gap give the other fit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a problem on unit-uniform observations.
Proved here: the exact swap condition for the specified folded wait and success tag.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem folded_wait_tag_swap (p q r P Q d : ℝ) (qp : 0 < q) (pq : q < p) (pu : p < 1)
    (rp : 0 < r) (rh : r < 1 / 2) :
    let J := fun (n : ℕ) (s : ℝ) => ∫ x in (0:ℝ)..s,((1-2*x)^n-(2*x-1)^n)
    let F := fun a b g : ℝ => let C := (1-a)*(1-b); let k := a*b/(1-C); let h := min g (1-g)
      (C,k*J 1 h,k*J 3 h,a*(1-b+b*g)/(1-C))
    F p q r=F P Q d ↔ (P=p ∧ Q=q ∧ d=r) ∨
      (P=q ∧ Q=p ∧ d=1-r ∧ p-q=p*q*(1-2*r)) := by
  intro J F
  have j₁ s : J 1 s=2*s*(1-s) := by
    have der x : HasDerivAt (fun x : ℝ => 2*x-2*x^2) ((1-2*x)^1-(2*x-1)^1) x := by
      apply (((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv
      norm_num; ring
    rw [show J 1 s=_ from intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      ((by fun_prop : Continuous (fun x : ℝ => (1-2*x)^1-(2*x-1)^1)).intervalIntegrable _ _)]; ring
  have j₃ s : J 3 s=2*s*(1-s)*(1-2*(s*(1-s))) := by
    have der x : HasDerivAt (fun x : ℝ => (1-(1-2*x)^4)/4) ((1-2*x)^3-(2*x-1)^3) x := by
      have v := ((((hasDerivAt_id x).const_mul 2).const_sub 1).pow 4).const_sub 1
      apply (v.div_const 4).congr_deriv
      dsimp [id]; ring
    rw [show J 3 s=_ from intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      ((by fun_prop : Continuous (fun x : ℝ => (1-2*x)^3-(2*x-1)^3)).intervalIntegrable _ _)]; ring
  have pp := qp.trans pq; have qu := pq.trans pu
  have den : 0<1-(1-p)*(1-q) := by nlinarith only [pp,mul_pos qp (sub_pos.mpr pu)]
  have w : 0<r*(1-r) := mul_pos rp (by linarith only [rh])
  have mr : min r (1-r)=r := min_eq_left (by linarith only [rh])
  dsimp only [F]; rw [mr]; simp only [Prod.mk.injEq,j₁,j₃]
  constructor
  · rintro ⟨c,f,j,t⟩; rw [←c] at f j t
    let s := min d (1-d)
    change _=P*Q/(1-(1-p)*(1-q))*(2*s*(1-s)) at f
    change _=P*Q/(1-(1-p)*(1-q))*(2*s*(1-s)*(1-2*(s*(1-s)))) at j
    field_simp [den.ne'] at f j t
    have z : r*(1-r)=s*(1-s) := by
      apply mul_left_cancel₀ (mul_pos (mul_pos pp qp) w).ne'; linear_combination
        (1-2*(s*(1-s)))/2*f-j/2
    have prod : p*q=P*Q := by
      apply (mul_right_cancel₀ w.ne'); linear_combination f-P*Q*z
    have sum : p+q=P+Q := by linear_combination prod-c
    have gap : d=r ∨ d=1-r := by
      have pair : (d-r)*(d-(1-r))=0 := by
        dsimp only [s] at z; rw [min_def] at z; split_ifs at z <;> linear_combination z
      exact (mul_eq_zero.mp pair).imp sub_eq_zero.mp sub_eq_zero.mp
    have pair : (P-p)*(P-q)=0 := by linear_combination prod-P*sum
    rcases mul_eq_zero.mp pair with l|l
    · have e := sub_eq_zero.mp l; subst P; have eq : Q=q := by linarith only [sum]
      subst Q
      left; refine ⟨rfl,rfl,?_⟩; apply mul_left_cancel₀ (mul_pos pp qp).ne'; linear_combination -t
    · have e := sub_eq_zero.mp l; subst P; have eq : Q=p := by linarith only [sum]
      subst Q
      rcases gap with z|z
      · subst d; exfalso; linarith only [t,pq]
      · subst d; right; exact ⟨rfl,rfl,rfl,by linarith only [t]⟩
  · rintro (⟨e,f,g⟩|⟨e,f,g,c⟩) <;> subst P <;> subst Q <;> subst d
    · rw [mr]; exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [sub_sub_cancel,min_eq_right (by linarith only [rh] : r≤1-r),
        mul_comm (1-q) (1-p),mul_comm q p]
      refine ⟨rfl,rfl,rfl,?_⟩; apply congrArg (fun x : ℝ => x/(1-(1-p)*(1-q))); linear_combination c

end InformationTheory
