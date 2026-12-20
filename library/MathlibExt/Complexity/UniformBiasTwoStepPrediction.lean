/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory Set intervalIntegral

/-- **Uniform-bias prefix integrals and the ratios for the next two bits.**
For natural numbers $a$ and $b$, let $W(i,j)=\int_0^1 p^i(1-p)^j\,dp$, $s=a+b+2$,
$m=W(a+1,b)/W(a,b)$ and $z=W(a+2,b)/W(a,b)$. Then $W(a,b)>0$, $m=(a+1)/s$,
$z=(a+1)(a+2)/(s(s+1))$ and $z-m^2=(a+1)(b+1)/(s^2(s+1))>0$. Draw $p$ uniformly from $[0,1]$
once and, conditional on $p$, draw the entire sequence independently with Bernoulli($p$) law. Then
$W(a,b)$ is the probability of one fixed prefix with $a$ successes and $b$ failures, $m$ is the
conditional probability that the next bit is a success, and $z$ the conditional probability that
the next two bits are both successes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks for the equality of three sampling laws,
one using a common uniform Bernoulli bias; equating those laws evaluates the prefix masses
$W(i,j)$. The next-success probability $(a+1)/(a+b+2)$ is Laplace's rule of succession (not
read; unverified). -/
theorem uniform_bias_two_step_prediction (a b : ℕ) :
    let W := fun i j : ℕ => ∫ p in (0:ℝ)..1,p^i*(1-p)^j
    let s := (a:ℝ)+b+2
    let m := W (a+1) b/W a b
    let z := W (a+2) b/W a b
    0 < W a b ∧ m=((a:ℝ)+1)/s ∧ z=((a:ℝ)+1)*(a+2)/(s*(s+1)) ∧
      z-m^2=((a:ℝ)+1)*(b+1)/(s^2*(s+1)) ∧ 0 < z-m^2 := by
  intro W s m z
  have pos i j : 0<W i j := by
    apply intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) ..) _ zero_lt_one
    intro t ht; exact mul_pos (pow_pos ht.1 _) (pow_pos (sub_pos.mpr ht.2) _)
  have recur (i j : ℕ) : W (i+1) j= W i j*(((i:ℝ)+1)/((i:ℝ)+j+2)) := by
    let f := fun p : ℝ => p^(i+1)*(1-p)^(j+1)
    let d := fun p : ℝ => ((i:ℝ)+1)*(p^i*(1-p)^j)-((i:ℝ)+j+2)*(p^(i+1)*(1-p)^j)
    have hd p : HasDerivAt f (d p) p := by
      apply (((hasDerivAt_id p).pow (i+1)).mul
        (((hasDerivAt_id p).const_sub 1).pow (j+1))).congr_deriv
      simp only [d,id_eq,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring
    have h := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun x _ => hd x)
      (show IntervalIntegrable d volume 0 1 from
        Continuous.intervalIntegrable (by dsimp [d]; fun_prop) ..)
    have h1 : IntervalIntegrable (fun p : ℝ => ((i:ℝ)+1)*(p^i*(1-p)^j)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) ..
    have h2 : IntervalIntegrable (fun p : ℝ => ((i:ℝ)+j+2)*(p^(i+1)*(1-p)^j)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) ..
    dsimp only [d] at h
    rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    change ((i:ℝ)+1)*W i j-((i:ℝ)+j+2)*W (i+1) j=f 1-f 0 at h; simp [f] at h
    field_simp; linarith only [h]
  have first : m=((a:ℝ)+1)/s := by dsimp only [m,s]; rw [recur]; field_simp [(pos a b).ne']
  have second : z=((a:ℝ)+1)*(a+2)/(s*(s+1)) := by
    dsimp only [z,s]; rw [show a+2=a+1+1 by omega,recur (a+1),recur a]; push_cast
    field_simp [(pos a b).ne']; ring
  have cov : z-m^2=((a:ℝ)+1)*(b+1)/(s^2*(s+1)) := by rw [first,second]; dsimp [s]; field_simp; ring
  exact ⟨pos a b,first,second,cov,by rw [cov]; dsimp [s]; positivity⟩

end MathlibExt.Probability
