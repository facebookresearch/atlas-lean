/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Set intervalIntegral

/-- **Hard Gaussian thresholding adds a positive boundary term to the derivative-only risk.**
For $X\sim N(\mu,v)$, $v>0$, set the estimate to zero on $(-a,a]$ and leave $X$ unchanged
outside, where $a\ge0$. The expected squared error minus the expected derivative-only
risk score is $2va(p(-a)+p(a))$, with $p$ the observation density. It is strictly positive
when $a>0$; endpoints of the threshold interval have probability zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.28, p. 335, uses Gaussian integration by parts for smooth
functions. For a discontinuous hard-threshold estimator, the exact extra term in the scalar
Gaussian squared-risk formula is proved here rather than attributed to the smooth identity. -/
theorem hard_threshold_gaussian_boundary_risk (μ a : ℝ) (v : NNReal) (hv : v ≠ 0) (ha : 0 ≤ a) :
    let G := gaussianReal μ v
    let p := gaussianPDFReal μ v
    let E := Ioc (-a) a
    let h := fun x : ℝ => if x∈E then 0 else x
    let Q := fun x : ℝ => (h x-x)^2+2*(v:ℝ)*(if x∈E then 0 else 1)-v
    let gap := (∫ x,(h x-μ)^2 ∂G)-(∫ x,Q x ∂G)
    gap=2*(v:ℝ)*a*(p (-a)+p a) ∧ (0<gap ↔ 0<a) := by
  classical
  intro G p E h Q gap
  have vp : 0<(v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have : NeZero v := ⟨hv⟩
  have pc : Continuous p := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_gaussianPDFReal_argument μ v x).continuousAt)
  have me : MeasurableSet E := measurableSet_Ioc
  have i2 : Integrable (fun x : ℝ => x^2) G := (memLp_id_gaussianReal 2).integrable_sq
  have i1 : Integrable (fun x : ℝ => x) G := (memLp_id_gaussianReal 2).integrable (by norm_num)
  have ib : Integrable (fun x : ℝ => (x-μ)^2) G := by
    have h := (i2.sub (i1.const_mul (2*μ))).add (integrable_const (μ^2)); apply h.congr
    filter_upwards with x; dsimp; ring
  have mean : (∫ x : ℝ,(x-μ)^2 ∂G)=(v:ℝ) := by
    have h := variance_eq_integral (μ := G) (X := fun x : ℝ => x) measurable_id.aemeasurable
    simpa [G] using h.symm
  let f := fun x : ℝ => -x^2+2*μ*x
  let g := fun x : ℝ => x^2-2*v
  have fi : Integrable f G := i2.neg.add (i1.const_mul _)
  have gi : Integrable g G := i2.sub (integrable_const _)
  have split1 x : (h x-μ)^2=(x-μ)^2+E.indicator f x := by by_cases e : x∈E <;> simp [h,e,f]; ring
  have split2 x : Q x=(v:ℝ)+E.indicator g x := by by_cases e : x∈E <;> simp [Q,h,e,g] <;> ring
  let d := fun x : ℝ => (2*(v:ℝ)-2*x*(x-μ))*p x
  have der x : HasDerivAt (fun x => 2*(v:ℝ)*(x*p x)) (d x) x := by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal_argument μ v x)).const_mul
      (2*(v:ℝ))
    apply h.congr_deriv; dsimp [d,p]; field_simp; ring
  have localIntegral : (∫ x in E,(f x-g x) ∂G)=∫ x in -a..a,d x := by
    rw [←MeasureTheory.integral_indicator me,integral_gaussianReal_eq_integral_smul hv,
      integral_of_le (by linarith : -a≤a),←MeasureTheory.integral_indicator measurableSet_Ioc]
    apply MeasureTheory.integral_congr_ae; filter_upwards with x
    by_cases e : x∈E <;> simp only [E] at e <;>
      simp [E,e,d,f,g,p,smul_eq_mul]; ring
  have eval : (∫ x in -a..a,d x)=2*(v:ℝ)*(a*p a)-2*(v:ℝ)*((-a)*p (-a)) := by
    apply integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (Continuous.intervalIntegrable (by dsimp only [d]; fun_prop) ..)
  have main : gap=2*(v:ℝ)*a*(p (-a)+p a) := by
    dsimp only [gap]; simp_rw [split1,split2]
    rw [MeasureTheory.integral_add ib (fi.indicator me),
      MeasureTheory.integral_add (integrable_const _) (gi.indicator me),mean,
      MeasureTheory.integral_const,probReal_univ,one_smul,MeasureTheory.integral_indicator me,
      MeasureTheory.integral_indicator me]
    have eq := localIntegral.trans eval
    rw [MeasureTheory.integral_sub fi.integrableOn gi.integrableOn] at eq
    linarith only [eq]
  refine ⟨main,?_⟩; rw [main]
  have ps : 0<p (-a)+p a := add_pos (gaussianPDFReal_pos _ _ _ hv) (gaussianPDFReal_pos _ _ _ hv)
  constructor
  · intro h; by_contra! e; have z := le_antisymm e ha; rw [z] at h; linarith
  · intro h; positivity

end MathlibExt.Probability
