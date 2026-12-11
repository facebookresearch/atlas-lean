/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Set Real Filter
open MathlibExt.Probability.Causality.MissingData

/-- **First-moment loss identifies a Gaussian halfline among events of the same mass.**
For a standard Gaussian and any measurable event with the same mass as $H=[t,\infty)$,
its unnormalized first moment is at most $\phi(t)$. The shortfall is exactly the integral
of $|x-t|$ on the symmetric difference with $H$. The shortfall is zero precisely for
events that agree with the halfline almost everywhere.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The
fixed-mass first-moment comparison with an upper halfline, its exact weighted disagreement and
almost-everywhere equality criterion for measurable events are proved here. -/
theorem gaussian_halfline_moment_deficit (t : ℝ) (S : Set ℝ) (hs : MeasurableSet S)
    (mass : (gaussianReal 0 1).real S = (gaussianReal 0 1).real (Ici t)) :
    let μ := gaussianReal 0 1
    let H := Ici t
    let D := (H \ S) ∪ (S \ H)
    gaussianPDFReal 0 1 t - (∫ x in S,x ∂μ) = ∫ x in D, |x-t| ∂μ ∧
      (∫ x in S,x ∂μ) ≤ gaussianPDFReal 0 1 t ∧
      ((∫ x in S,x ∂μ)=gaussianPDFReal 0 1 t ↔ S =ᵐ[μ] H) := by
  classical
  intro μ H D
  have hH : MeasurableSet H := measurableSet_Ici
  have hD : MeasurableSet D := (hH.diff hs).union (hs.diff hH)
  have ii : Integrable (fun x : ℝ => x) μ := IsGaussian.integrable_id
  have tail : (∫ x in H,x ∂μ)=gaussianPDFReal 0 1 t := by
    have law : HasLaw id (gaussianReal 0 1) μ := HasLaw.id
    have h := integral_cond_selectionError_eq (c := -t) law measurable_id
    rw [show μ[|{ω | - -t ≤ id ω}] =
        (μ {ω | - -t ≤ id ω})⁻¹ • μ.restrict {ω | - -t ≤ id ω} from rfl,
      integral_smul_measure,ENNReal.toReal_inv,←Measure.real_def,measureReal_selection_eq_cdf law,
      smul_eq_mul,inverseMillsRatio] at h
    have hp : cdf (gaussianReal 0 1) (-t) ≠ 0 := by
      intro bad; have p := inverseMillsRatio_pos (-t); simp [inverseMillsRatio,bad] at p
    field_simp [hp] at h
    change (∫ x in {ω : ℝ | t ≤ ω}, x ∂μ) = _
    simpa [id_def,gaussianPDFReal] using h
  let f := fun x : ℝ => x-t
  have fi : Integrable f μ := ii.sub (integrable_const t)
  have centered (A : Set ℝ) : (∫ x in A, f x ∂μ)=(∫ x in A,x ∂μ)-μ.real A*t := by
    dsimp only [f]; rw [integral_sub ii.restrict (integrable_const t),setIntegral_const,smul_eq_mul]
  have e : D.indicator (fun x => |x-t|) = fun x => H.indicator f x - S.indicator f x := by
    funext x; by_cases h : t ≤ x
    · by_cases s : x∈S <;> simp [D,H,h,s,f,abs_of_nonneg (sub_nonneg.mpr h)]
    · have hn : |x-t|=t-x := by rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
      by_cases s : x∈S <;> simp [D,H,h,s,f,hn]
  have iden : gaussianPDFReal 0 1 t - (∫ x in S,x ∂μ) = ∫ x in D, |x-t| ∂μ := by
    rw [←integral_indicator hD,e,integral_sub (fi.indicator hH) (fi.indicator hs),
      integral_indicator hH,
      integral_indicator hs,centered,centered,tail,mass]
    ring
  have nonneg : 0 ≤ ∫ x in D, |x-t| ∂μ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨iden,by linarith,?_⟩
  have hzi := integral_eq_zero_iff_of_nonneg (f := D.indicator (fun x => |x-t|))
    (fun x => indicator_nonneg (fun _ _ => abs_nonneg _) x) (fi.abs.indicator hD)
  rw [integral_indicator hD] at hzi
  have nz : ∀ᵐ x ∂μ, x ≠ t := by
    let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact μ.ae_ne t
  constructor
  · intro eq; filter_upwards [hzi.mp (by linarith),nz] with x hx ne
    by_contra h; have mem : x∈D := by simp [D]; tauto
    rw [indicator_of_mem mem] at hx; exact ne (sub_eq_zero.mp (abs_eq_zero.mp hx))
  · intro eq; have van : (∫ x in D, |x-t| ∂μ)=0 := by
      apply hzi.mpr; filter_upwards [eq] with x hx
      have h : x∉D := by simp [D]; tauto
      exact indicator_of_notMem h _
    linarith

end MathlibExt.Probability
