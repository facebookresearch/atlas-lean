/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **A posterior divergence gives the exact likelihood gain of Gaussian mean shift.**
Take a finite nonempty family of real centers with positive weights and common variance
$v>0$. Let $L$ be the mixture density up to a constant, $p_x$ the posterior weights at
$x$, and $m_x$ their weighted center. Then $\log L(y)-\log L(x)$ is the sum of
$((x-m_x)^2-(y-m_x)^2)/(2v)$ and $D(p_x\Vert p_y)$. Moving to $m_x$ increases
log likelihood by at least $(m_x-x)^2/(2v)$, strictly if the position changes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the Gaussian density. The exact
log-likelihood change for a finite mixture of equal-variance translates, its posterior
relative-entropy remainder and the quantitative improvement at the posterior mean are proved
here. -/
theorem gaussian_mean_shift_ascent {I : Type*} [Fintype I] [Nonempty I] (u w : I → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) :
    let k := fun x i => w i*exp (-((x-u i)^2)/(2*v))
    let L := fun x => ∑ i,k x i
    let p := fun x i => k x i/L x
    let m := fun x => ∑ i,p x i*u i
    let D := fun x y => ∑ i,p x i*log (p x i/p y i)
    (∀ x y, log (L y)-log (L x) = ((x-m x)^2-(y-m x)^2)/(2*v)+D x y) ∧
      (∀ x, (m x-x)^2/(2*v) ≤ log (L (m x))-log (L x)) ∧
      ∀ x, log (L (m x)) > log (L x) ↔ m x ≠ x := by
  classical
  intro k L p m D
  have kp x i : 0<k x i := mul_pos (hw _) (exp_pos _)
  have lp x : 0<L x := sum_pos (fun i _ => kp x i) univ_nonempty
  have pp x i : 0<p x i := div_pos (kp x i) (lp x)
  have mass x : (∑ i,p x i)=1 := by dsimp only [p]; rw [←sum_div]; exact div_self (lp _).ne'
  have positive x y : 0≤D x y := by
    have le i := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (pp y i) (pp x i))) (pp x i).le
    have per i : p x i-p y i ≤ p x i*log (p x i/p y i) := by
      have e := le i; have cancel : p x i*(p y i/p x i)=p y i := by field_simp [(pp x i).ne']
      rw [log_div (pp y i).ne' (pp x i).ne',mul_sub,mul_sub,
        cancel,mul_one] at e
      rw [log_div (pp x i).ne' (pp y i).ne']; linarith only [e]
    have e := sum_le_sum (s := univ) (fun i _ => per i)
    simpa only [sum_sub_distrib,mass,sub_self] using e
  have exactGain x y : log (L y)-log (L x)=((x-m x)^2-(y-m x)^2)/(2*v)+D x y := by
    have id i : p x i*log (p x i/p y i)=
        p x i*(log (L y)-log (L x)+(y^2-x^2)/(2*v)) + p x i*u i*((x-y)/v) := by
      rw [log_div (pp x i).ne' (pp y i).ne']; dsimp only [p]
      rw [log_div (kp x i).ne' (lp x).ne',log_div (kp y i).ne' (lp y).ne']
      rw [show log (k x i)=log (w i)-((x-u i)^2)/(2*v) by
        simp [k,log_mul (hw i).ne' (exp_pos _).ne',neg_div,sub_eq_add_neg],show
          log (k y i)=log (w i)-((y-u i)^2)/(2*v) by
        simp [k,log_mul (hw i).ne' (exp_pos _).ne',neg_div,sub_eq_add_neg]]
      ring
    dsimp only [D]; simp_rw [id,sum_add_distrib,←sum_mul,mass,one_mul]; dsimp only [m]; ring
  have lower x : (m x-x)^2/(2*v)≤log (L (m x))-log (L x) := by
    rw [exactGain,sub_self,zero_pow (by decide : 2≠0),sub_zero,sub_sq_comm (m x) x]
    linarith only [positive x (m x)]
  refine ⟨exactGain,lower,?_⟩; intro x; constructor
  · rintro gt eq; rw [eq] at gt; exact lt_irrefl _ gt
  · intro ne; have h := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity : 0<2*v)
    linarith only [h,lower x]

end MathlibExt.Probability
