/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open MeasureTheory ProbabilityTheory Set Real

private lemma bounded_test {μ : Measure ℝ} [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : Integrable f μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2

private lemma tail_mass (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    (∫ x, (Ioi t).indicator (fun _ => (1:ℝ)) x ∂expMeasure r) = exp (-(r*t)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have h : (expMeasure r).real (Iic t) = 1 - exp (-(r*t)) :=
    measureReal_le_of_hasLaw_expMeasure hr HasLaw.id ht
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, h]; ring

/-- **The one-sample exponential testing frontier is attained by an upper tail.**
Test a unit-rate exponential law against an exponential alternative with rate $r>1$.
Among all randomized tests whose null acceptance probability is at least $e^{-t}$, the
smallest alternative acceptance probability is $e^{-rt}$ for every $t\ge0$. Accepting the
null precisely above $t$ reaches both values. This gives the frontier for every positive
null acceptance level and takes no large-sample limit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, asks for the exponential testing region and
an optimal test. The threshold result for a faster alternative is proved here using the
actual exponential measures; the multiple-observation question is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_tail_testing_envelope {r t : ℝ} (hr : 1 < r) (ht : 0 ≤ t) :
    let g := (Ioi t).indicator (fun _ => (1 : ℝ))
    (∫ x, g x ∂expMeasure 1) = exp (-t) ∧ (∫ x, g x ∂expMeasure r) = exp (-(r*t)) ∧
      ∀ f : ℝ → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
        exp (-t) ≤ (∫ x, f x ∂expMeasure 1) → exp (-(r*t)) ≤ ∫ x, f x ∂expMeasure r := by
  intro g
  have rp := zero_lt_one.trans hr
  let _ := isProbabilityMeasure_expMeasure rp
  let _ := isProbabilityMeasure_expMeasure (r := (1:ℝ)) zero_lt_one
  have gp : (∫ x, g x ∂expMeasure 1) = exp (-t) := by simpa [g] using tail_mass 1 t zero_lt_one ht
  have gq := tail_mass r t rp ht
  refine ⟨gp, gq, ?_⟩
  intro f mf bounds accept
  have mg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have gb x : g x ∈ Icc (0 : ℝ) 1 := by by_cases h : x ∈ Ioi t <;> simp [g,h]
  let u := fun x => f x - g x
  have up : Integrable u (expMeasure 1) := (bounded_test f mf bounds).sub (bounded_test g mg gb)
  have uq : Integrable u (expMeasure r) := (bounded_test f mf bounds).sub (bounded_test g mg gb)
  let P := fun x : ℝ => (1:ℝ)*exp (-(1*x))*u x
  let Q := fun x : ℝ => r*exp (-(r*x))*u x
  let c := r*exp (-((r-1)*t))
  have cp : 0 < c := mul_pos rp (exp_pos _)
  have point x : c * P x ≤ Q x := by
    have eq : Q x = (r * exp (-((r-1)*x))) * P x := by
      have ex : exp (-(r*x)) = exp (-((r-1)*x)) * exp (-x) := by
        rw [← exp_add]; congr 1; ring
      dsimp only [Q,P]; rw [one_mul,one_mul,ex]; ring
    rw [eq]; by_cases h : t < x
    · apply mul_le_mul_of_nonpos_right
      · apply mul_le_mul_of_nonneg_left _ rp.le; apply exp_le_exp.mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr h.le)]
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1:ℝ)*exp (-(1*x)))
        dsimp only [u,g]; simp only [indicator_of_mem (show x ∈ Ioi t from h)]
        exact sub_nonpos.mpr (bounds x).2
    · apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_left _ rp.le; apply exp_le_exp.mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr (le_of_not_gt h))]
      · apply mul_nonneg (by positivity : 0 ≤ (1:ℝ)*exp (-(1*x)))
        dsimp only [u,g]; simp only [indicator_of_notMem (show x ∉ Ioi t from h),sub_zero]
        exact (bounds x).1
  have ip : IntegrableOn P (Ioi 0) := (integrable_expMeasure_iff zero_lt_one).mp up
  have iq : IntegrableOn Q (Ioi 0) := (integrable_expMeasure_iff rp).mp uq
  have h := integral_mono (ip.const_mul c) iq point
  change (∫ x in Ioi (0 : ℝ), c*P x) ≤ ∫ x in Ioi (0 : ℝ), Q x at h
  rw [integral_const_mul] at h
  have ep : (∫ x in Ioi (0 : ℝ), P x) = ∫ x, u x ∂expMeasure 1 :=
    (integral_expMeasure_eq_setIntegral zero_lt_one u).symm
  have eq : (∫ x in Ioi (0 : ℝ), Q x) = ∫ x, u x ∂expMeasure r :=
    (integral_expMeasure_eq_setIntegral rp u).symm
  rw [ep,eq,integral_sub (bounded_test f mf bounds) (bounded_test g mg gb),
    integral_sub (bounded_test f mf bounds) (bounded_test g mg gb)] at h
  change (∫ x, g x ∂expMeasure r) = _ at gq
  rw [gp,gq] at h
  linarith only [h,mul_nonneg cp.le (sub_nonneg.mpr accept)]

end InformationTheory
