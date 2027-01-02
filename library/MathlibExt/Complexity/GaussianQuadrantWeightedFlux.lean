/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import MathlibExt.Probability.Distributions.GaussianErf
import Mathlib.Tactic

/-!
# A weighted Gaussian quadrant integral

O'Donnell's equation (9.17) integrates in the opposite order, at equal thresholds. The
integrand is absolutely integrable over the quadrant (the weight is a polynomial and the
density decays like a Gaussian), so by Fubini's theorem the two orders give the same value,
and the equal-threshold case of `gaussian_quadrant_weighted_flux` agrees with (9.17).
Unequal thresholds, and correlations outside the range treated in the exercise, are
extensions proved here. This module proves only the iterated integral in the stated order.
-/

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Real Filter Set
open scoped Topology

/-- **Two weighted Gaussian tail integrations give the density at the threshold corner.**
For $|r|<1$ let $g_r(x,y)=\exp(-(x^2-2rxy+y^2)/(2v))/(2\pi\sqrt v)$ be the unit-marginal
bivariate normal density with correlation $r$, where $v=1-r^2$, and let $a,b$ be real
thresholds. Then:
* for every real $x$, $\int_{y>b}(y-rx)\,g_r(x,y)\,dy=v\,g_r(x,b)$;
* integrating first in $y>b$ and then in $x>a$,
  $\int_{x>a}\int_{y>b}(y-rx)(x-rb)\,g_r(x,y)\,dy\,dx=v^2g_r(a,b)$;
* at equal thresholds $b=a$, this iterated integral equals
  $v^{3/2}\exp(-a^2/(1+r))/(2\pi)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.24(b), equation (9.17), p. 274, which asks for the
weighted double integral at equal thresholds, integrating in the opposite order. The identity
for independently chosen real thresholds, and the first clause, are proved here. -/
theorem gaussian_quadrant_weighted_flux {r : ℝ} (hr : |r| < 1) (a b : ℝ) :
    let v := 1-r^2
    let K := 1/(2*π*sqrt v)
    let g := fun x y : ℝ => K*exp (-(x^2-2*r*x*y+y^2)/(2*v))
    let J := fun s t : ℝ => ∫ x in Ioi s, ∫ y in Ioi t,(y-r*x)*(x-r*t)*g x y
    (∀ x, (∫ y in Ioi b,(y-r*x)*g x y)=v*g x b) ∧ J a b=v^2*g a b ∧
      J a a=v*sqrt v*exp (-a^2/(1+r))/(2*π) := by
  intro v K g J
  have vp : 0<v := by
    dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp hr).2)
      (show 0<1+r by linarith [(abs_lt.mp hr).1])]
  have fact x y : g x y=(K*exp (-x^2/2))*exp (-((y-r*x)^2)/(2*v)) := by
    dsimp only [g]; rw [mul_assoc K,← exp_add]; congr 2
    field_simp [vp.ne']; dsimp only [v]; ring
  have flip x y : g x y=g y x := by dsimp only [g]; congr 3; ring
  have one x t : (∫ y in Ioi t,(y-r*x)*g x y)=v*g x t := by
    have e y : (y-r*x)*g x y=(K*exp (-x^2/2))*((y-r*x)*exp (-((y-r*x)^2)/(2*v))) := by
      rw [fact]; ring
    simp_rw [e]; rw [integral_const_mul,
      ProbabilityTheory.integral_Ioi_sub_mul_exp_neg_sq_div vp,fact]; ring
  have two s t : J s t=v^2*g s t := by
    have e x y : (y-r*x)*(x-r*t)*g x y=(x-r*t)*((y-r*x)*g x y) := by ring
    dsimp only [J]; simp_rw [e,integral_const_mul,one]
    have f x : (x-r*t)*(v*g x t)=v*((x-r*t)*g t x) := by rw [flip x t]; ring
    simp_rw [f]; rw [integral_const_mul,one,flip t s]; ring
  refine ⟨fun x => one x b,two a b,?_⟩; rw [two]; dsimp only [g,K]
  have ew : -(a^2-2*r*a*a+a^2)/(2*v)= -a^2/(1+r) := by
    have rp : 0<1+r := by linarith [(abs_lt.mp hr).1]
    field_simp [rp.ne',vp.ne']; dsimp only [v]; ring
  rw [ew]; field_simp [(sqrt_pos.mpr vp).ne']; rw [sq_sqrt vp.le]

end MathlibExt.Complexity
