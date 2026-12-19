/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

/-- **Centering minimizes every positive absolute power loss under standard Gaussian noise.**
For a standard real Gaussian $Z$, a shift $a\in\mathbb R$ and a radius $r\ge0$, the event
$|Z-a|\le r$ has probability no greater than $|Z|\le r$. Thus the expected loss
$E[|Z-a|^q]$ is minimized at zero for every real $q>0$, including exponents below one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.5, Lemma 28.5 and its proof, p. 570, give scalar Gaussian centering by
comparison of positive-radius intervals. In §28.6, Lemmas 28.9–28.10, p. 572, the bowl-shaped
loss and symmetric convex set results also cover all positive powers and radius zero. The two
inequalities are proved here for the standard real Gaussian.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_center_small_ball (a : ℝ) :
    let μ := gaussianReal 0 1
    (∀ r : ℝ, 0 ≤ r → μ {x | |x - a| ≤ r} ≤ μ {x | |x| ≤ r}) ∧
      ∀ q : ℝ, 0 < q → (∫ x, |x|^q ∂μ) ≤ ∫ x, |x - a|^q ∂μ := by
  intro μ
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have small r (hr : 0≤r) : μ {x | |x-a| ≤ r} ≤ μ {x | |x| ≤ r} := by
    let F := fun c : ℝ => cdf μ (c+r)-cdf μ (c-r)
    have mass c : μ.real {x | |x-c| ≤ r} = F c := by
      have eq : {x : ℝ | |x-c| ≤ r}=Icc (c-r) (c+r) := by
        ext x; change |x-c| ≤ r ↔ _; rw [abs_le]; change _ ↔ c-r ≤ x ∧ x ≤ c+r
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      have sub : Ioc (c-r) (c+r) = Iic (c+r) \ Iic (c-r) := by ext x; simp [and_comm]
      rw [eq,measureReal_def,← measure_congr Ioc_ae_eq_Icc,← measureReal_def,sub,
        measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
      simp [F,cdf_eq_real]
    have der c : HasDerivAt F (gaussianPDFReal 0 1 (c+r)-gaussianPDFReal 0 1 (c-r)) c := by
      have h := ((hasDerivAt_stdNormal_cdf (c+r)).comp c ((hasDerivAt_id c).add_const r)).sub
        ((hasDerivAt_stdNormal_cdf (c-r)).comp c ((hasDerivAt_id c).sub_const r))
      change HasDerivAt F _ c at h; simpa only [mul_one] using h
    have anti : AntitoneOn F (Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun c _ => (der c).continuousAt.continuousWithinAt) (fun c _ => (der c).hasDerivWithinAt)
      intro c hc; have cp : 0 ≤ c := interior_subset hc
      simp only [gaussianPDFReal_def]; apply sub_nonpos.mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [mul_nonneg cp hr]
    have even c : F (-c)=F c  := by
      dsimp [F,μ]
      rw [show -c+r=-(c-r) by ring,show -c-r=-(c+r) by ring,
        cdf_gaussianReal_neg,cdf_gaussianReal_neg]; ring
    have bound : F a ≤ F 0 := by
      rcases le_total 0 a with ha|ha
      · exact anti (by simp) ha ha
      · rw [← even a]; exact anti (by simp) (neg_nonneg.mpr ha) (neg_nonneg.mpr ha)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change μ.real _ ≤ μ.real _; rw [mass]; simpa only [sub_zero] using bound.trans_eq (mass 0).symm
  refine ⟨small,?_⟩; intro q hq
  have integrable (a : ℝ) : Integrable (fun x => |x-a|^q) μ := by
    have mid := (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal q)
      ENNReal.ofReal_ne_top).sub
      (memLp_const a)
    simpa only [Real.norm_eq_abs, Pi.sub_apply, id_eq, ENNReal.toReal_ofReal hq.le] using
      mid.integrable_norm_rpow'
  have lc (a : ℝ) := lintegral_eq_lintegral_meas_lt μ (f := fun x => |x-a|^q)
    (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _) (by fun_prop)
  have le : (∫⁻ x, ENNReal.ofReal (|x-0|^q) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (|x-a|^q) ∂μ := by
    rw [lc,lc]; apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let r := t^(q⁻¹); have r0 : 0≤r := rpow_nonneg (le_of_lt ht) _
    have eq b : {x : ℝ | t < |x-b|^q} = {x | |x-b| ≤ r}ᶜ := by
      ext x; change t < |x-b|^q ↔ ¬ |x-b| ≤ r
      rw [not_le,← rpow_lt_rpow_iff r0 (abs_nonneg _) hq]
      dsimp only [r]; rw [rpow_inv_rpow (le_of_lt ht) hq.ne']
    simp_rw [eq]; simp only [sub_zero]
    rw [measure_compl (measurableSet_le (by fun_prop) measurable_const) (measure_ne_top _ _),
      measure_compl (measurableSet_le (by fun_prop) measurable_const) (measure_ne_top _ _)]
    exact tsub_le_tsub_left (small r r0) _
  have convertI (b : ℝ) := integral_eq_lintegral_of_nonneg_ae (μ := μ) (f := fun x => |x-b|^q)
    (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _) (integrable b).aestronglyMeasurable
  have fin := (integrable a).lintegral_lt_top
  simpa only [sub_zero] using (show (∫ x, |x-0|^q ∂μ) ≤ ∫ x, |x-a|^q ∂μ by
    rw [convertI,convertI]; exact ENNReal.toReal_mono fin.ne le)

end InformationTheory
