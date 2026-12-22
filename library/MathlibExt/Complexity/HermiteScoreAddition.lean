/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset Polynomial

private noncomputable def gen (z t : ℝ) := exp (z*t-t^2/2)

private lemma at_zero (n : ℕ) (z : ℝ) : iteratedDeriv n (gen z) 0=aeval z (hermite n) := by
  let f := fun t : ℝ => exp (-(t^2/2))
  have eq : gen z=fun t => exp (z^2/2)*f (z-t) := by
    funext t; dsimp [gen,f]; rw [← exp_add]; congr 1; ring
  rw [eq,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_sub]
  simp only [sub_zero,smul_eq_mul, iteratedDeriv_eq_iterate]
  rw [hermite_eq_deriv_gaussian']; ring

/-- **Hermite scores expand explicitly after a shift or a variance-preserving mixture.**
Write $H_n$ for the probabilists' Hermite polynomial, without factorial normalization.
For any real $x,y$, translating $y$ by $x$ gives the binomial sum with terms
$x^iH_{n-i}(y)$. If real $a,b$ satisfy $a^2+b^2=1$, evaluating $H_n$ at $ax+by$
instead gives the binomial sum with terms $a^i b^{n-i}H_i(x)H_{n-i}(y)$.
Both identities include order zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.11, p. 371, which asks for translation of the probabilists’
Hermite polynomials and the corresponding addition formula for normalized Hermite polynomials
with square-root weights. Both are proved here, with the mixture written in the equivalent
unnormalized binomial convention and permitting signed weights on the unit circle. -/
theorem hermite_score_addition (n : ℕ) (x y : ℝ) :
    let H := fun (j : ℕ) (z : ℝ) => Polynomial.aeval z (Polynomial.hermite j)
    H n (x+y) = ∑ i ∈ range (n+1), (n.choose i : ℝ)*x^i*H (n-i) y ∧
      ∀ a b : ℝ, a^2+b^2=1 → H n (a*x+b*y) = ∑ i ∈ range (n+1),
        (n.choose i : ℝ)*a^i*b^(n-i)*H i x*H (n-i) y := by
  intro H
  have reg (z : ℝ) (m : ℕ) : ContDiff ℝ m (gen z) := by unfold gen; fun_prop
  constructor
  · have split : gen (x+y)=(fun t => exp (x*t))*gen y := by
      funext t; simp only [Pi.mul_apply,gen, ← exp_add]; congr 1; ring
    change aeval (x+y) (hermite n)=_
    rw [← at_zero,split,iteratedDeriv_mul (by fun_prop) (reg y n).contDiffAt]
    simp only [iteratedDeriv_exp_const_mul,mul_zero,exp_zero,mul_one,at_zero,H]
  · intro a b h
    have split : gen (a*x+b*y)=(fun t => gen x (a*t))*(fun t => gen y (b*t)) := by
      funext t; simp only [Pi.mul_apply,gen, ← exp_add]; congr 1
      linear_combination (t^2/2)*h
    have smooth (z c : ℝ) : ContDiffAt ℝ n (fun t => gen z (c*t)) 0 :=
      ((reg z n).comp (by fun_prop)).contDiffAt
    change aeval (a*x+b*y) (hermite n)=_
    rw [← at_zero,split,iteratedDeriv_mul (smooth x a) (smooth y b)]
    apply sum_congr rfl; intro i _; rw [iteratedDeriv_comp_const_mul (reg x i),
      iteratedDeriv_comp_const_mul (reg y (n-i))]; simp only [mul_zero,at_zero,H]; ring

end MathlibExt.Complexity
