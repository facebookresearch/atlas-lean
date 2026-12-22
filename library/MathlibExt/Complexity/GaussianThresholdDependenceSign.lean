/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set MeasureTheory ProbabilityTheory Function

private noncomputable abbrev γ := gaussianReal 0 1

private lemma slices (s : Set (ℝ × ℝ)) (h : MeasurableSet s) :
    (γ.prod γ).real s = ∫ x, γ.real {y | (x,y)∈s} ∂γ := by
  rw [← integral_indicator_one h,integral_prod]; swap
  · exact (integrable_const (1:ℝ)).indicator h
  apply integral_congr_ae; apply ae_of_all; intro x
  have eq : (fun y => s.indicator (1 : (ℝ × ℝ) → ℝ) (x,y))=({y | (x,y)∈s} : Set ℝ).indicator 1 := by
    funext y; by_cases e : (x,y)∈s <;> simp [indicator,e]
  change (∫ y,s.indicator (1 : (ℝ × ℝ) → ℝ) (x,y) ∂γ)=_
  rw [eq]; exact integral_indicator_one (s := {y | (x,y)∈s}) (measurable_prodMk_left h)

private lemma leftGap (f : ℝ → ℝ) (hf : Integrable f γ) (dec : StrictAnti f) (t : ℝ) :
    γ.real (Iic t) * (∫ x,f x ∂γ) < ∫ x in Iic t,f x ∂γ := by
  let a := γ.real (Iic t)
  have cdfStrict := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1:NNReal)≠0)
  have ap : 0<a := by
    rw [show a=cdf γ t from (cdf_eq_real ..).symm]
    exact (cdf_nonneg _ (t-1)).trans_lt (cdfStrict (by linarith : t-1<t))
  have a1 : a<1 := by
    rw [show a=cdf γ t from (cdf_eq_real ..).symm]
    exact (cdfStrict (by linarith : t<t+1)).trans_le (cdf_le_one _ _)
  have rc : γ.real (Ioi t)=1-a := by rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
  have l : a*f t ≤ ∫ x in Iic t,f x ∂γ := by
    have le := setIntegral_mono_on (integrable_const (μ := γ.restrict (Iic t)) (f t))
      hf.integrableOn
      measurableSet_Iic (fun x hx => dec.antitone hx)
    simpa [a] using le
  have diff : 0 < ∫ x in Ioi t,f t-f x ∂γ := by
    apply (integral_pos_iff_support_of_nonneg_ae _ ((integrable_const _).sub hf.integrableOn)).mpr
    · have e : Ioi t ⊆ support (fun x => f t-f x) := fun x hx => (sub_pos.mpr (dec hx)).ne'
      apply lt_of_lt_of_le _ (measure_mono e)
      rw [Measure.restrict_apply measurableSet_Ioi,inter_self]
      exact pos_iff_ne_zero.mpr fun h => by
        have := rc; rw [measureReal_def,h,ENNReal.toReal_zero] at this; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (sub_pos.mpr (dec hx)).le
  rw [integral_sub (integrable_const _) hf.integrableOn,setIntegral_const,smul_eq_mul,rc] at diff
  have total := integral_add_compl (measurableSet_Iic (a := t)) hf
  rw [compl_Iic] at total; change a*(∫ x,f x ∂γ) < _; rw [← total]
  nlinarith only [mul_pos ap diff,mul_nonneg (sub_nonneg.mpr a1.le) (sub_nonneg.mpr l)]

/-- **Every pair of finite Gaussian thresholds detects the sign of an interior correlation.**
Let $X,Z$ be independent standard normals, let $-1<r<1$, and put $Y=rX+\sqrt{1-r^2}Z$.
For all real $a,b$, the product $P(X\le a)P(Y\le b)$ equals $\Phi(a)\Phi(b)$, where $\Phi$ is
the standard normal distribution function. The joint probability $P(X\le a,Y\le b)$ is
strictly larger than this product when $r>0$, strictly smaller when $r<0$, and equal to it
when $r=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.19(c), p. 374, which asks for strict comparison of Gaussian
quadrant mass with the product of the two marginal masses according to the sign of the
correlation. This declaration proves the case $-1<r<1$ of that exercise; the cases $r=\pm1$ are
not covered here. The independent-normal representation and finite real thresholds are used
here. -/
theorem gaussian_threshold_dependence_sign (r a b : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    let μ := gaussianReal 0 1
    let s := sqrt (1-r^2)
    let Q := (μ.prod μ).real {z | z.1 ≤ a ∧ r*z.1+s*z.2 ≤ b}
    let B := μ.real (Iic a) * (μ.prod μ).real {z | r*z.1+s*z.2 ≤ b}
    B = cdf μ a * cdf μ b ∧ (0<r → B<Q) ∧ (r<0 → Q<B) ∧ (r=0 → Q=B) := by
  intro μ s Q B
  have sp : 0<s := sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0<1+r)])
  have lawX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod μ) := ⟨by fun_prop,by simp⟩
  have lawZ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ (μ.prod μ) := ⟨by fun_prop,by simp⟩
  have independent : IndepFun (fun z : ℝ × ℝ => r*z.1) (fun z => s*z.2) (μ.prod μ) :=
    indepFun_prod (by fun_prop : Measurable (fun x : ℝ => r*x)) (by fun_prop)
  have sumLaw := gaussianReal_add_gaussianReal_of_indepFun independent
    (gaussianReal_const_mul lawX r) (gaussianReal_const_mul lawZ s)
  have var : NNReal.mk (r^2) (sq_nonneg r) + NNReal.mk (s^2) (sq_nonneg s) = 1 := by
    ext; change r^2+s^2=1; dsimp [s]; rw [sq_sqrt (sqrt_pos.mp sp).le]; ring
  simp only [mul_zero,add_zero,mul_one] at sumLaw
  rw [var] at sumLaw
  have marginal : (μ.prod μ).real {z | r*z.1+s*z.2 ≤ b}=cdf μ b := by
    rw [cdf_eq_real]; change _ = (gaussianReal 0 1).real (Iic b); conv_rhs => rw [← sumLaw]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]; rfl
  refine ⟨by dsimp only [B]; rw [marginal,cdf_eq_real μ a],?_⟩
  let F x := cdf μ ((b-r*x)/s)
  have ms : MeasurableSet {z : ℝ × ℝ | r*z.1+s*z.2 ≤ b} :=
    measurableSet_le (by fun_prop) measurable_const
  have ix (x : ℝ) : {y : ℝ | r*x+s*y≤b}=Iic ((b-r*x)/s) := by
    ext y; change r*x+s*y≤b ↔ y≤_; rw [le_div_iff₀ sp]; constructor <;> intro h <;> linarith
  have base : B=μ.real (Iic a)*(∫ x,F x ∂μ) := by
    dsimp only [B]; rw [slices _ ms]; congr 1; apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change μ.real {y | r*x+s*y≤b}=F x; rw [ix]; exact (cdf_eq_real ..).symm
  have joint : Q=∫ x in Iic a,F x ∂μ := by
    have meas : MeasurableSet {z : ℝ × ℝ | z.1 ≤ a ∧ r*z.1+s*z.2 ≤ b} :=
      (measurableSet_le measurable_fst measurable_const).inter ms
    dsimp only [Q]; rw [slices _ meas,
      ← integral_indicator measurableSet_Iic]; apply integral_congr_ae; apply ae_of_all; intro x
    by_cases e : x≤a
    · simp [Set.indicator,e,ix,cdf_eq_real,F,μ,γ]
    · simp [Set.indicator,e]
  have int : Integrable F μ := Integrable.of_bound (by
      exact ((continuous_cdf_gaussianReal 0 one_ne_zero).comp (by fun_prop)).aestronglyMeasurable) 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cdf_nonneg ..)]; exact cdf_le_one ..)
  have inc := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1:NNReal)≠0)
  rw [base,joint]; refine ⟨?_,?_,?_⟩
  · intro pos; apply leftGap F int; intro x y lt; apply inc
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos pos (sub_pos.mpr lt)]) sp
  · intro neg; have d : StrictAnti (fun x => -F x) := by
      intro x y lt; apply neg_lt_neg; apply inc; apply div_lt_div_of_pos_right _ sp
      nlinarith only [mul_neg_of_neg_of_pos neg (sub_pos.mpr lt)]
    have h := leftGap _ int.neg d a
    change μ.real (Iic a)*(∫ x,-F x ∂μ) < ∫ x in Iic a,-F x ∂μ at h
    simp only [integral_neg] at h; linarith
  · rintro rfl; simp [F]

end MathlibExt.Complexity
