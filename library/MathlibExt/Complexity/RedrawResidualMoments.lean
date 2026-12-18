/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset
open scoped BigOperators

/-- **Influence bounds the L^p norms, p ≥ 1, of the coordinate residual of a ±1-valued function.**
Draw a context and an independent symbol from finite probability laws. A response $f$ takes
only the values $-1,1$. Subtract its symbol average in each context to form $D$ and write
$I=\mathbb E D^2$, the influence of this symbol. For real $p\ge1$, the probability norm
$\|D\|_p$ is at most $2I^{1/p}$; for $1\le p\le2$ it is at most $I^{1/p}$.
The context can comprise all the other letters of a product input.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.10(a–b), p. 236, which asks for two moment bounds on a sign-
valued response using Proposition 8.24, p. 214. The finite weighted-fiber formulation and the
bounds are proved here. -/
theorem redraw_residual_moments {A X : Type*} [Fintype A] [Fintype X]
    (u : {d : X → ℝ // (∑ x, d x) = 1}) (w : A → ℝ) (hu : ∀ x, 0 ≤ u.val x) (hw : ∀ a, 0 ≤ w a)
    (law : (∑ a, w a) = 1) (f : X → A → ℝ)
    (sign : ∀ x a, f x a = -1 ∨ f x a = 1) (p : ℝ) (hp : 1 ≤ p) :
    let D := fun x a => f x a - ∑ b, w b * f x b
    let M := fun q : ℝ => ∑ x, u.val x * ∑ a, w a * |D x a| ^ q
    let I := ∑ x, u.val x * ∑ a, w a * (D x a)^2
    (M p)^(1/p) ≤ 2 * I^(1/p) ∧ (p ≤ 2 → (M p)^(1/p) ≤ I^(1/p)) := by
  intro D M I
  let m x := ∑ a, w a*f x a
  have range x : -1≤m x ∧ m x≤1 := by
    have left := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
      (show -1≤f x a by rcases sign x a with h|h <;> rw [h]; norm_num) (hw a)
    have right := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
      (show f x a≤1 by rcases sign x a with h|h <;> rw [h]; norm_num) (hw a)
    simpa [m,law] using And.intro left right
  have small x a : |D x a|≤2 := by
    change |f x a-m x|≤2; rcases sign x a with ne|ne <;> rw [ne,abs_le] <;>
      constructor <;> linarith only [(range x).1,(range x).2]
  have fiber x : (∑ a,w a*|D x a|)=∑ a,w a*(D x a)^2 := by
    have absid a : |D x a|=1-f x a*m x := by
      change |f x a-m x|=_; rcases sign x a with ne|ne <;> rw [ne]
      · rw [abs_of_nonpos (by linarith only [(range x).1])]; ring
      · rw [abs_of_nonneg (by linarith only [(range x).2])]; ring
    have other a : w a*(D x a)^2=w a-2*(w a*f x a)*m x +w a*(m x)^2 := by
      change w a*(f x a-m x)^2=_; rcases sign x a with ne|ne <;> rw [ne] <;> ring
    simp_rw [absid,other,mul_sub,mul_one];
    simp only [← mul_assoc]
    simp_rw [show ∀ a, 2*w a*f x a*m x=2*((w a*f x a)*m x) by intro a; ring]
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul]
    simp only [law]; change 1-m x*m x=1-2*(m x*m x)+1*(m x)^2; ring
  let E (h : X → A → ℝ) := ∑ x,u.val x*∑ a,w a*h x a
  have mono (v z : X → A → ℝ) (h : ∀ x a,v x a≤z x a) : E v≤E z := by
    apply sum_le_sum; intro x _; apply mul_le_mul_of_nonneg_left _ (hu _); apply sum_le_sum
    intro a _; exact mul_le_mul_of_nonneg_left (h ..) (hw _)
  have Eadd (v z : X → A → ℝ) : E (fun x a => v x a+z x a)=E v+E z := by
    simp only [E,mul_add,sum_add_distrib]
  have Esc (c : ℝ) (v : X → A → ℝ) : E (fun x a => c*v x a)=c*E v := by
    simp only [E,mul_left_comm (w _ ) c,mul_left_comm (u.val _) c,mul_sum]
  have EI : E (fun x a => |D x a|)=I := by dsimp only [E,I]; simp_rw [fiber]
  have Mp : 0≤M p := sum_nonneg fun x _ => mul_nonneg (hu x) (sum_nonneg fun a _ =>
    mul_nonneg (hw a) (rpow_nonneg (abs_nonneg _) _))
  have In : 0≤I := sum_nonneg fun x _ => mul_nonneg (hu x) (sum_nonneg fun a _ =>
    mul_nonneg (hw a) (sq_nonneg _))
  have pp : 0<p := by linarith
  constructor
  · have H : M p≤2^p*I := by
      rw [← EI, ← Esc]; apply mono; intro x a; let t := |D x a|
      have t0 : 0≤t := abs_nonneg _
      have bound := rpow_le_rpow t0 (small x a) (sub_nonneg.mpr hp)
      have factor : t^p=t^(p-1)*t := by
        have A := rpow_add_of_nonneg t0 (sub_nonneg.mpr hp) zero_le_one
        simpa only [sub_add_cancel,rpow_one] using A
      change t^p≤_*t; rw [factor]; gcongr
      exact (bound.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
    apply (rpow_le_rpow Mp H (by positivity)).trans_eq
    rw [mul_rpow (by positivity) In,one_div,rpow_rpow_inv (by norm_num) pp.ne']
  · intro h2; apply rpow_le_rpow Mp _ (by positivity)
    have H : M p≤E (fun x a => (2-p)*|D x a|+(p-1)*(D x a)^2) := by
      apply mono; intro x a; let t := |D x a|; have t0 : 0≤t := abs_nonneg _
      have G := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h2) (sub_nonneg.mpr hp)
        t0 (sq_nonneg t) (show 2-p+(p-1)=1 by ring)
      rw [← rpow_natCast_mul t0, ← rpow_add_of_nonneg t0 (by linarith) (by positivity),
        show 2-p+((2:ℕ):ℝ)*(p-1)=p by push_cast; ring] at G
      simpa only [t,sq_abs] using G
    rw [Eadd,Esc,Esc,EI] at H; change M p≤(2-p)*I+(p-1)*I at H; linarith only [H]

end MathlibExt.Complexity
