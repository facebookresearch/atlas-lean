/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open ProbabilityTheory Real

open scoped BigOperators

/-- **Two opposite Gaussian likelihoods give a hyperbolic-tangent sign estimate.**
Observe a fair sign through Gaussian densities of means $a,-a$ and a common variance $v>0$.
For every observation $x$, the normalized likelihoods have mean $m=\tanh(ax/v)$.
The posterior squared-error risk at $t$ equals $1-m^2+(t-m)^2$, so it has unique
minimizer $m$ and minimum $1-m^2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. Bayes
updating for a fair sign with observation laws of means ±a and common variance v>0, the
hyperbolic-tangent estimator and its exact conditional squared-error risk are proved here. -/
theorem fair_sign_gaussian_bayes_risk (a x : ℝ) (v : NNReal) (hv : v ≠ 0) :
    let L := gaussianPDFReal a v x
    let R := gaussianPDFReal (-a) v x
    let p := L/(L+R)
    let m := tanh (a*x/v)
    let loss := fun t : ℝ => p*(1-t)^2+(1-p)*(-1-t)^2
    0 < p ∧ p < 1 ∧ 2*p-1=m ∧ (∀ t,loss t=1-m^2+(t-m)^2) ∧
      ∀ t,loss m ≤ loss t ∧ (loss t=loss m ↔ t=m) := by
  intro L R p m loss
  have l : 0<L := gaussianPDFReal_pos _ _ _ hv
  have r : 0<R := gaussianPDFReal_pos _ _ _ hv
  have vv : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let b := a*x/(v:ℝ)
  let w := (sqrt (2*π*v))⁻¹*exp (-(x^2+a^2)/(2*v))
  have factor (s : ℝ) (e : s^2=a^2) : gaussianPDFReal s v x=w*exp (s*x/v) := by
    dsimp only [w,gaussianPDFReal_def]; rw [mul_assoc _ (exp _) (exp _),←exp_add]
    congr 2; field_simp; nlinarith only [e]
  have lf : L=w*exp b := factor a rfl
  have rf : R=w*exp (-b) := by simpa [b,neg_mul,neg_div] using factor (-a) (neg_sq a)
  have wp : w≠0 := by intro eq; rw [lf,eq,zero_mul] at l; linarith
  have mean : 2*p-1=m := by
    dsimp only [p,m]; rw [tanh_eq,lf,rf]
    change 2*(w*exp b/(w*exp b+w*exp (-b)))-1=(exp b-exp (-b))/(exp b+exp (-b))
    rw [←mul_add,mul_div_mul_left _ _ wp]; field_simp; ring
  have risk t : loss t=1-m^2+(t-m)^2 := by dsimp only [loss]; rw [←mean]; ring
  refine ⟨div_pos l (add_pos l r),(div_lt_one (add_pos l r)).mpr (by linarith),mean,risk,?_⟩
  intro t; rw [risk,risk]; constructor
  · nlinarith only [sq_nonneg (t-m)]
  · constructor
    · intro e; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [e] : (t-m)^2=0))
    · rintro rfl; ring

end MathlibExt.Probability
