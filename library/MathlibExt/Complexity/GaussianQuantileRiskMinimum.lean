/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianErf
public import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real Set

/-- **The unique minimum of Gaussian asymmetric absolute loss is the density at its quantile.**
For $0<p<1$ and a standard Gaussian $Z$, use loss $p(Z-t)_++(1-p)(t-Z)_+$. Its expectation
is $\phi(t)+t(\Phi(t)-p)$ and its derivative is $\Phi(t)-p$. Thus its unique minimizer
is the $p$-quantile, where the risk equals $\phi(\Phi^{-1}(p))$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density and cdf. The
explicit asymmetric absolute-loss risk, its derivative, the unique minimizing quantile, and the
minimum value equal to the density at that quantile are proved here for levels strictly between
zero and one. -/
theorem gaussian_quantile_risk_minimum (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    let μ := gaussianReal 0 1
    let F := cdf μ
    let φ := gaussianPDFReal 0 1
    let q := cdfQuantile μ p
    let R := fun t : ℝ => ∫ x,p*max (x-t) 0+(1-p)*max (t-x) 0 ∂μ
    (∀ t,R t=φ t+t*(F t-p)) ∧ (∀ t,HasDerivAt R (F t-p) t) ∧
      R q=φ q ∧ ∀ t,φ q ≤ R t ∧ (R t=φ q ↔ t=q) := by
  intro μ F φ q R
  have form t : R t=φ t+t*(F t-p) := by
    have ii : Integrable (fun x : ℝ => x) μ := (memLp_id_gaussianReal 1).integrable (by norm_num)
    have it : Integrable (fun x : ℝ => x-t) μ := ii.sub (integrable_const t)
    have pos : Integrable (fun x : ℝ => max (x-t) 0) μ := by
      have e : (fun x : ℝ => max (x-t) 0)=(Ioi t).indicator (fun x => x-t) := by
        funext x; by_cases h : t<x
        · simp [Set.indicator,h,max_eq_left (sub_nonneg.mpr h.le)]
        · simp [Set.indicator,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      rw [e]; exact it.indicator measurableSet_Ioi
    have ex x : p*max (x-t) 0+(1-p)*max (t-x) 0=max (x-t) 0+(p-1)*(x-t) := by
      rcases le_total x t with h|h
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
    dsimp only [R]; simp_rw [ex]; rw [integral_add pos (it.const_mul _),integral_const_mul,
      integral_sub ii (integrable_const _),integral_id_gaussianReal,integral_const,
      probReal_univ,one_smul]
    rw [integral_max_sub_gaussianReal 0 t one_ne_zero]; dsimp only [φ,F,μ]
    simp only [NNReal.coe_one,zero_sub,mul_one,neg_sq]
    rw [show -t / sqrt 2 = -(t / sqrt 2) by ring,erf_neg,cdf_gaussianReal_std_eq_erf]
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]; rw [one_div,sqrt_inv]; ring
  have deriv t : HasDerivAt R (F t-p) t := by
    rw [funext form]
    have h := (hasDerivAt_gaussianPDFReal_argument 0 1 t).add
      ((hasDerivAt_id t).mul ((hasDerivAt_stdNormal_cdf t).sub_const p))
    apply h.congr_deriv; simp [F,μ]
  have fq : F q=p := cdf_cdfQuantile_eq_of_continuous μ
    (continuous_cdf_gaussianReal 0 one_ne_zero) hp
  have hit : R q=φ q := by rw [form,fq]; ring
  have mono : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
  have dec : StrictAntiOn R (Iic q) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _)
      (fun t _ => (deriv t).continuousAt.continuousWithinAt)
    rw [interior_Iic]; intro t ht; rw [(deriv t).deriv,←fq]; exact sub_neg.mpr (mono ht)
  have inc : StrictMonoOn R (Ici q) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t _ => (deriv t).continuousAt.continuousWithinAt)
    rw [interior_Ici]; intro t ht; rw [(deriv t).deriv,←fq]; exact sub_pos.mpr (mono ht)
  refine ⟨form,deriv,hit,?_⟩; intro t; rw [←hit]; rcases lt_trichotomy t q with l|l|l
  · have h := dec l.le (le_refl q) l; exact ⟨h.le,iff_of_false h.ne' l.ne⟩
  · simp [l]
  · have h := inc (le_refl q) l.le l; exact ⟨h.le,iff_of_false h.ne' l.ne'⟩

end MathlibExt.Probability
