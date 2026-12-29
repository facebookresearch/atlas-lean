/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open ProbabilityTheory MeasureTheory Set Real

/-- **First integral and Gaussian law for the Gaussian profile equation at a horizontal tangent.**
On an open interval let $U>0$, $U'=v$ and $v'=-1/U$. At a point $c$ with $v(c)=0$,
write $h=U(c)$. Then $U(x)\exp(v(x)^2/2)=h$, and the standard normal distribution
function at $-v(x)$ equals $1/2+(x-c)\phi(0)/h$, for every $x$ in the interval, where
$\phi$ is the standard normal density.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.43, p. 139, asks for the Gaussian isoperimetric profile’s
second-order equation and concavity. The first integral $U\exp(v^2/2)$ and the affine law for
the standard normal distribution function at $-v$, for any positive solution on an open
interval with a horizontal tangent, are proved here. -/
theorem gaussian_profile_peak_reconstruction (a b c : ℝ) (hc : c ∈ Ioo a b)
    (U v : ℝ → ℝ) (pos : ∀ x ∈ Ioo a b, 0 < U x)
    (du : ∀ x ∈ Ioo a b, HasDerivAt U (v x) x)
    (dv : ∀ x ∈ Ioo a b, HasDerivAt v (-1 / U x) x) (flat : v c = 0) :
    ∀ x ∈ Ioo a b, U x * exp (v x^2/2) = U c ∧
      cdf (gaussianReal 0 1) (-v x) = 1/2 + (x-c)*gaussianPDFReal 0 1 0/U c := by
  let E := fun x => U x*exp (v x^2/2)
  have dE x (hx : x ∈ Ioo a b) : HasDerivAt E 0 x := by
    have d := (du x hx).mul ((((dv x hx).pow 2).div_const 2).exp)
    convert d using 1; field_simp [(pos x hx).ne']; ring
  have energy x (hx : x ∈ Ioo a b) : E x=U c := by
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (dE x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dE x hx).deriv) hx hc
    simpa [E,flat] using h
  let G := fun x => cdf (gaussianReal 0 1) (-v x)
  let k := gaussianPDFReal 0 1 0 / U c
  have derivG x (hx : x ∈ Ioo a b) : HasDerivAt G k x := by
    have d := (hasDerivAt_stdNormal_cdf (-v x)).comp x (dv x hx).neg
    apply d.congr_deriv
    have en := energy x hx; change U x*exp (v x^2/2)=U c at en
    dsimp only [k]; simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,zero_pow two_ne_zero,
      neg_zero,zero_div,exp_zero,mul_one,neg_sq,neg_div,neg_neg]
    rw [←en,exp_neg]; ring
  have constG x (hx : x ∈ Ioo a b) : HasDerivAt (fun z => G z-z*k) 0 x := by
    exact ((derivG x hx).sub ((hasDerivAt_id x).mul_const k)).congr_deriv (by ring)
  intro x hx; refine ⟨energy x hx,?_⟩
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (constG y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (constG y hy).deriv) hx hc
  change G x-x*k=G c-c*k at h
  have h0 : G c=1/2 := by simp [G,flat,cdf_gaussianReal_zero]
  rw [h0] at h
  change G x = _
  calc G x = 1/2+(x-c)*k := by linarith only [h]
       _ = _ := by dsimp [k]; ring

end MathlibExt.Probability
