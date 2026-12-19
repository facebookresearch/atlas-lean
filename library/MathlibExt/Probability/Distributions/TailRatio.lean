/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.EReal.Lemmas
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Distributions.GaussianTail

/-! # Normal-scale tail risks -/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace WantedExt.Probability.TailRatio

/-- **Tail ratio and tail risk of a random variable.** For a measurable square-integrable $z$
with positive standard deviation $\sigma$, let $p_\tau$ be the probability of a drop strictly
below the mean minus $\tau\sigma$. For $\tau>0$ the ratio is $\log p_\tau/\log\Phi(-\tau)$,
where $\Phi$ is the standard normal CDF; it is $+\infty$ when $p_\tau=0$. Tail risk means that
the ratio tends to zero as $\tau$ tends to infinity.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Microeconomic Origins of Macroeconomic
Tail Risks*, [§II.A, (4) and Definition 1, pp. 61–62](https://economics.mit.edu/sites/default/files/publications/Microeconomic%20Origins%20of%20Macroeconomic%20Tail%20Risks..pdf#page=8).
The convention at zero event probability is explicit here, not in (4). -/
public noncomputable def tailRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (hz : Measurable z) (hz₂ : MemLp z 2 μ)
    (hσ : 0 < Real.sqrt (variance z μ)) :
    {d : (Set.Ioi (0 : ℝ) → EReal) × Prop //
      (∀ τ : Set.Ioi (0 : ℝ),
        let p := μ {ω | z ω < (∫ ω, z ω ∂μ) - τ.1 * Real.sqrt (variance z μ)}
        (p = 0 → d.1 τ = ⊤) ∧
        (p ≠ 0 → d.1 τ =
          ((Real.log p.toReal / Real.log (cdf (gaussianReal 0 1) (-τ.1)) : ℝ) : EReal))) ∧
      (d.2 ↔ Tendsto d.1 atTop (𝓝 (0 : EReal)))} := by
  classical
  -- Compute the standardized left tail from the law and its first two raw moments.
  let ν := μ.map z
  let m := ∫ x, x ∂ν
  let σ := √((∫ x : ℝ, x ^ 2 ∂ν) - m ^ 2)
  let p := fun τ : Ioi (0 : ℝ) ↦ ν {x | (x - m) / σ < -τ.1}
  let r := fun τ ↦ if p τ = 0 then (⊤ : EReal) else
    ((log (p τ).toReal / log (cdf (gaussianReal 0 1) (-τ.1)) : ℝ) : EReal)
  have hm : m = ∫ ω, z ω ∂μ := integral_map hz.aemeasurable aestronglyMeasurable_id
  have hs : σ = √(variance z μ) := by
    rw [variance_eq_sub hz₂]; dsimp only [σ]; rw [hm, integral_map hz.aemeasurable (by fun_prop)]
    rfl
  refine ⟨⟨r, Tendsto r atTop (𝓝 0)⟩, fun τ ↦ ?_, Iff.rfl⟩
  have hp : p τ = μ {ω | z ω < (∫ ω, z ω ∂μ) - τ.1 * √(variance z μ)} := by
    rw [show p τ = μ.map z _ from rfl, Measure.map_apply hz (measurableSet_lt (by fun_prop)
      measurable_const)]; congr 1; ext ω
    change (z ω - m) / σ < -τ.1 ↔ _
    rw [hs, hm, div_lt_iff₀ hσ]; simp only [mem_ofPred_eq, neg_mul]
    constructor <;> intro h <;> linarith
  dsimp only [r]; rw [hp]; exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩

private noncomputable abbrev Φ := cdf (gaussianReal 0 1)

-- Integrate the normal density on a unit interval in the left tail. This lower bound and
-- the usual upper bound have the same leading term after taking logarithms.
private lemma normal_lower {t : ℝ} (ht : 0 ≤ t) :
    (√(2 * π))⁻¹ * exp (-((t + 1) ^ 2) / 2) ≤ Φ (-t) := by
  let S := Icc (-t - 1) (-t)
  let c := (√(2 * π))⁻¹ * exp (-((t + 1) ^ 2) / 2)
  have hv : volume.real S = 1 := by
    rw [Real.volume_real_Icc_of_le (by linarith : -t - 1 ≤ -t)]; ring
  have hS : volume S ≠ ⊤ := measure_Icc_lt_top.ne
  calc c = ∫ _ in S, c := by rw [setIntegral_const, hv, one_smul]
       _ ≤ ∫ x in S, gaussianPDFReal 0 1 x := by
         apply setIntegral_mono_on (integrableOn_const hS) (integrable_gaussianPDFReal _ _).restrict
           measurableSet_Icc
         intro x hx
         have hx₁ := hx.1; have hx₂ := hx.2
         change -t - 1 ≤ x at hx₁; change x ≤ -t at hx₂
         simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, c]
         apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
         nlinarith [mul_nonneg (show 0 ≤ t + 1 + x by linarith) (show 0 ≤ t + 1 - x by linarith)]
       _ = (gaussianReal 0 1).real S := by
         rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
           ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
             fun x _ ↦ gaussianPDFReal_nonneg _ _ x)]
       _ ≤ Φ (-t) := by rw [cdf_eq_real]; exact measureReal_mono (fun _ h ↦ h.2)

/-- **Logarithmic decay of the standard normal tail.** If $\Phi$ is the standard normal CDF,
then $\log\Phi(-t)/t^2$ tends to $-1/2$ as $t$ tends to infinity.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Microeconomic Origins of Macroeconomic
Tail Risks*, [Appendix A, Lemma A.1, p. 85](https://economics.mit.edu/sites/default/files/publications/Microeconomic%20Origins%20of%20Macroeconomic%20Tail%20Risks..pdf#page=32). -/
public theorem tendsto_log_gaussian_tail_div_sq :
    Tendsto (fun t : ℝ ↦ log (cdf (gaussianReal 0 1) (-t)) / t ^ 2) atTop (𝓝 (-(1 / 2))) := by
  let c := (√(2 * π))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hl : Tendsto (fun t : ℝ ↦ log c * t⁻¹ ^ 2 - (1 + t⁻¹) ^ 2 / 2) atTop (𝓝 (-(1 / 2))) := by
    convert ((tendsto_const_nhds (x := log c)).mul (hinv.pow 2)).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 2 |>.div_const 2) using 1; norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := Real.log_le_log (mul_pos hc (exp_pos _)) (normal_lower ht.le)
    rw [Real.log_mul hc.ne' (exp_pos _).ne', log_exp] at h
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    convert h using 1; field_simp; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have lo := (mul_pos hc (exp_pos _)).trans_le (normal_lower ht.le)
    have he : Φ (-t) = (gaussianReal 0 1).real (Ioi t) := by
      rw [cdf_gaussianReal_neg, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ]
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussianReal_Ioi_le_half_exp ht.le)
    rw [ENNReal.toReal_ofReal (by positivity)] at hu
    have upper : Φ (-t) ≤ exp (-t ^ 2 / 2) :=
      he.le.trans (hu.trans (by linarith [exp_pos (-t ^ 2 / 2)]))
    have h := Real.log_le_log lo upper
    rw [log_exp] at h; exact (div_le_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)

/-- **A quadratic-scale criterion for tail risk.** For a measurable square-integrable real
variable with positive standard deviation, let $p_t$ be the probability of falling strictly
more than $t$ standard deviations below its mean. Tail risk holds exactly when $p_t>0$ for
every $t>0$ and $\log(p_t)/t^2\to0$ as $t\to\infty$.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Microeconomic Origins of Macroeconomic
Tail Risks*, [§II.A, (4), Definition 1, and Appendix A, Lemma A.1](https://economics.mit.edu/sites/default/files/publications/Microeconomic%20Origins%20of%20Macroeconomic%20Tail%20Risks..pdf#page=32),
give the ratio and its normal-tail scale. The equivalence with the explicit positive-tail
condition under the infinite-ratio convention is derived here. -/
public theorem tailRisk_iff_subquadratic_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ) (hz : Measurable z)
    (hz₂ : MemLp z 2 μ) (hσ : 0 < √(variance z μ)) :
    let p := fun t : Ioi (0 : ℝ) ↦ μ {ω | z ω < (∫ ω, z ω ∂μ) - t.1 * √(variance z μ)}
    (tailRatio μ z hz hz₂ hσ).val.2 ↔
      (∀ t, 0 < p t) ∧ Tendsto (fun t ↦ log (p t).toReal / t.1 ^ 2) atTop (𝓝 0) := by
  intro p
  let d := tailRatio μ z hz hz₂ hσ
  have coeTop : Tendsto (fun t : Ioi (0 : ℝ) ↦ t.1) atTop atTop := (map_val_Ioi_atTop 0).le
  let g := fun t : Ioi (0 : ℝ) ↦ log (Φ (-t.1)) / t.1 ^ 2
  have hg : Tendsto g atTop (𝓝 (-(1 / 2))) := tendsto_log_gaussian_tail_div_sq.comp coeTop
  have ant : Antitone p := by
    intro s t h; exact measure_mono fun ω (hw : z ω < _ - t.1 * _) ↦
      hw.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right (show s.1 ≤ t.1 from h) hσ.le) _)
  have repr (pos : ∀ t, 0 < p t) :
      d.val.2 ↔ Tendsto (fun t ↦ log (p t).toReal / log (Φ (-t.1))) atTop (𝓝 0) := by
    rw [d.property.2]; have eqr := funext fun t ↦ (d.property.1 t).2 (pos t).ne'
    rw [eqr]; exact EReal.tendsto_coe
  constructor
  · intro risk
    have hfin := (d.property.2.mp risk).eventually_ne (by norm_num : (0 : EReal) ≠ ⊤)
    have pos (t : Ioi (0 : ℝ)) : 0 < p t := by
      obtain ⟨s, hne, hts⟩ := (hfin.and (eventually_ge_atTop t)).exists
      have hps : p s ≠ 0 := fun he ↦ hne ((d.property.1 s).1 he)
      exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hps) (ant hts)
    refine ⟨pos, ?_⟩
    have hr := ((repr pos).mp risk).mul hg
    rw [zero_mul] at hr; apply hr.congr'
    filter_upwards [hg.eventually_ne (show -(1 / 2 : ℝ) ≠ 0 by norm_num)] with t h
    have hn : log (Φ (-t.1)) ≠ 0 := fun he ↦ h (by simp [g, he])
    dsimp [g]; field_simp
  · rintro ⟨pos, h⟩; apply (repr pos).mpr
    have H := h.div hg (by norm_num); rw [zero_div] at H
    exact H.congr fun t ↦ div_div_div_cancel_right₀ (pow_ne_zero 2 t.property.ne') _ _

end WantedExt.Probability.TailRatio
