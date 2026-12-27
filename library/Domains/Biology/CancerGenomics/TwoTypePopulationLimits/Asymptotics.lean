/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.IntegratedBalance
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Growth of a scheduled forest

When immigration grows faster than a clone, the discounted immigration count is averaged
against a decaying exponential. At equality the average is uniform. In the remaining regime
the discounted inputs are integrable and determine a random limiting value.
-/

open MeasureTheory Filter Set Topology Real MathlibExt.Biology.Biophysics.CompartmentKinetics
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

local notation "Ω" => BirthDeathTumourTree.Noise

variable {s : ℕ → ℝ≥0∞} {w : Ω} {b d q r t L : ℝ}

private theorem convolution_limit {g f : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, 0 ≤ x → ‖f x‖ ≤ B) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun t ↦ ∫ x in (0 : ℝ)..t, g x * f (t - x)) atTop
      (𝓝 ((∫ x in Ioi (0 : ℝ), g x) * L)) := by
  let G := fun t x ↦ (Iic t).indicator (fun u ↦ g u * f (t - u)) x
  have h : Tendsto (fun t ↦ ∫ x in Ioi (0 : ℝ), G t x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), g x * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖ * B) ?_ ?_
      (hg.norm.mul_const B) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      exact (hg.aestronglyMeasurable.mul
        (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).indicator
        measurableSet_Iic
    · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_
      unfold G
      by_cases hx : x ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hx), norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _ (sub_nonneg.mpr hx)) (norm_nonneg _)
      · have hB := (norm_nonneg _).trans (hb 0 le_rfl)
        rw [indicator_of_notMem (mt mem_Iic.mp hx), norm_zero]
        positivity
    · refine Eventually.of_forall fun x ↦ ?_
      have ht : Tendsto (fun t ↦ t - x) atTop atTop :=
        tendsto_atTop_add_const_right _ (-x) tendsto_id
      apply ((hf.comp ht).const_mul (g x)).congr'
      filter_upwards [eventually_ge_atTop x] with t hxt
      simp [G, hxt]
  rw [integral_mul_const] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold G
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le ht]

private theorem average_limit {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hb : ∀ x, 0 ≤ x → ‖f x‖ ≤ B) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun t ↦ t⁻¹ * ∫ x in (0 : ℝ)..t, f x) atTop (𝓝 L) := by
  have h : Tendsto (fun t : ℝ ↦ ∫ x in Ioc (0 : ℝ) 1, f (t * x)) atTop
      (𝓝 (∫ _ in Ioc (0 : ℝ) 1, L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      (Eventually.of_forall fun t ↦
        (hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hb _ (mul_nonneg ht hx.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hf.comp (tendsto_id.atTop_mul_const hx.1)
  simp only [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f ht.ne', mul_zero, mul_one, smul_eq_mul]

private theorem root_bound (hf : LocallyFinite s b d w) (hr : 0 < r)
    (hi : Tendsto (fun t ↦ exp (-r * t) * (roots s t).ncard) atTop (𝓝 L)) :
    ∃ B, ∀ t : ℝ, 0 ≤ t → ‖exp (-r * t) * (roots s t).ncard‖ ≤ B := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hi.eventually_lt_const (lt_add_one L))
  refine ⟨max (L + 1) (roots s T).ncard, fun t ht ↦ ?_⟩
  rw [norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases le_total T t with h | h
  · exact le_max_of_le_left (hT t h).le
  · refine le_max_of_le_right (le_trans ?_ (hf.mono_roots h))
    exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by nlinarith))

/-- Difference of the discounted division and death errors at rate `r`. -/
@[expose] public def residual (s : ℕ → ℝ≥0∞) (b d r : ℝ) (w : Ω) (t : ℝ) : ℝ :=
  exp (-r * t) * (err s b d true w t - err s b d false w t)

/-- The sufficient event gives integrability of the discounted difference on positive time. -/
public theorem Good.residual_integrable (h : Good b d q r s w) :
    IntegrableOn (residual s b d r w) (Ioi 0) := by
  unfold residual
  simp only [mul_sub]
  exact (h.2 true).1.sub (h.2 false).1

private theorem split_area (h : Good b d q r s w) (hg : 0 < b + d) (hq : 0 < q) (ht : 0 ≤ t) :
    exp (-r * t) * area s b d w t =
      (∫ x in (0 : ℝ)..t, exp (-(r - (b - d)) * x) *
        (exp (-r * (t - x)) * (roots s (t - x)).ncard)) +
      ∫ x in (0 : ℝ)..t, residual s b d r w x * exp (-(r - (b - d)) * (t - x)) := by
  have hf : LocallyFinite s b d w := h.finite hq
  let e := fun x ↦ exp (-(r - (b - d)) * (t - x))
  let f := fun x ↦ e x * (exp (-r * x) * (roots s x).ncard)
  have hi : IntervalIntegrable f volume 0 t :=
    (hf.mono_roots.intervalIntegrable.continuousOn_mul (by fun_prop)).continuousOn_mul
      (by unfold e; fun_prop)
  have hj : IntervalIntegrable (residual s b d r w) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (h.residual_integrable.mono_set Ioc_subset_Ioi_self)
  have hk : IntervalIntegrable (fun x ↦ residual s b d r w x * e x) volume 0 t :=
    hj.mul_continuousOn (by unfold e; fun_prop)
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) f t
  simp only [f, e, sub_sub_cancel, sub_self, sub_zero] at he
  rw [he, ← intervalIntegral.integral_add hi hk,
    show exp (-r * t) = exp (-(r - (b - d)) * t) * exp (-(b - d) * t) by
      rw [← exp_add]; congr 1; ring, mul_assoc, hf.integrating_factor hg ht,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have hx : exp (-(r - (b - d)) * t) * exp (-(b - d) * x) = e x * exp (-r * x) := by
    unfold e
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  dsimp only [f, residual]
  rw [← mul_assoc, hx]
  ring

/-- On the sufficient event at `q > 0` with positive total rate, if `r` is positive and
strictly exceeds the growth rate, a root limit `L` at rate `r` gives the population limit
`r L / (r - (b - d))` at that rate. -/
public theorem Good.slower (h : Good b d q r s w) (hg : 0 < b + d) (hq : 0 < q) (hr : 0 < r)
    (hlt : b - d < r) (hi : Tendsto (fun t ↦ exp (-r * t) * (roots s t).ncard) atTop (𝓝 L)) :
    Tendsto (fun t ↦ exp (-r * t) * size s b d w t) atTop (𝓝 (r * L / (r - (b - d)))) := by
  have hf : LocallyFinite s b d w := h.finite hq
  obtain ⟨B, hb⟩ := root_bound hf hr hi
  have hδ := sub_pos.mpr hlt
  have h₁ := convolution_limit (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0)
    (Measurable.mul (by fun_prop) hf.mono_roots.measurable) hb hi
  have h₂ := convolution_limit h.residual_integrable (by fun_prop)
    (B := 1) (fun t ht ↦ by
      rw [norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by nlinarith)) (tendsto_exp_neg_mul hδ)
  have ha : Tendsto (fun t ↦ scale r 0 t * area s b d w t) atTop (𝓝 (L / (r - (b - d)))) := by
    have hc := h₁.add h₂
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hδ), mul_zero, exp_zero, mul_zero, add_zero,
      show (-1 : ℝ) / -(r - (b - d)) * L = L / (r - (b - d)) by rw [neg_div_neg_eq]; ring] at hc
    apply hc.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa only [scale, pow_zero, one_mul, Pi.mul_apply] using (split_area h hg hq ht).symm
  have hc := h.size_limit hg hq hr 0 ha (K := L) (by simpa [scale] using hi)
  rw [show L + (b - d) * (L / (r - (b - d))) = r * L / (r - (b - d)) by
    field_simp; ring] at hc
  simpa [scale] using hc

/-- On the sufficient event at `q > 0` with positive total rate and growth `r > 0`, a root
limit `L` at rate `r` gives limit `r L` after an additional division by time. -/
public theorem Good.equal (h : Good b d q r s w) (hg : 0 < b + d) (hq : 0 < q) (hr : 0 < r)
    (he : b - d = r) (hi : Tendsto (fun t ↦ exp (-r * t) * (roots s t).ncard) atTop (𝓝 L)) :
    Tendsto (fun t ↦ t⁻¹ * exp (-r * t) * size s b d w t) atTop (𝓝 (r * L)) := by
  have hf : LocallyFinite s b d w := h.finite hq
  obtain ⟨B, hb⟩ := root_bound hf hr hi
  have h₁ := average_limit (Measurable.mul (by fun_prop) hf.mono_roots.measurable) hb hi
  have h₂ := tendsto_inv_atTop_zero.mul
    (intervalIntegral_tendsto_integral_Ioi 0 h.residual_integrable tendsto_id)
  have ha : Tendsto (fun t ↦ scale r 1 t * area s b d w t) atTop (𝓝 L) := by
    have hc := h₁.add h₂
    rw [zero_mul, add_zero] at hc
    apply hc.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    have ha := hf.integrating_factor hg ht
    rw [he] at ha
    have he' : IntervalIntegrable (residual s b d r w) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (h.residual_integrable.mono_set Ioc_subset_Ioi_self)
    have hi' : IntervalIntegrable (fun x ↦ exp (-r * x) * (roots s x).ncard) volume 0 t :=
      hf.mono_roots.intervalIntegrable.continuousOn_mul (by fun_prop)
    simp only [scale, pow_one, Pi.mul_apply, id_eq, mul_assoc, ha,
      ← mul_add, ← intervalIntegral.integral_add hi' he']
    simp only [residual, mul_add]
  have hz : Tendsto (fun t ↦ scale r 1 t * (roots s t).ncard) atTop (𝓝 0) := by
    simpa [scale, mul_assoc] using tendsto_inv_atTop_zero.mul hi
  simpa [scale, he] using h.size_limit hg hq hr 1 ha hz

/-- The discounted time integral at the growth rate, split into immigration and fluctuations.
Each integral is zero by convention if its integrand is not integrable. -/
@[expose] public def mass (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) : ℝ :=
  (∫ x in Ioi (0 : ℝ), exp (-(b - d) * x) * (roots s x).ncard) +
    ∫ x in Ioi (0 : ℝ), residual s b d (b - d) w x

/-- With positive total and growth rates, on the sufficient event at `q > 0`, if the root
count discounted at the growth rate is integrable and tends to zero, the discounted area tends
to `mass` and the discounted population to the growth rate times `mass`. -/
public theorem Good.dominant (h : Good b d q (b - d) s w) (hg : 0 < b + d) (hq : 0 < q)
    (hr : 0 < b - d) (hi : IntegrableOn (fun t ↦ exp (-(b - d) * t) * (roots s t).ncard) (Ioi 0))
    (hz : Tendsto (fun t ↦ exp (-(b - d) * t) * (roots s t).ncard) atTop (𝓝 0)) :
    Tendsto (fun t ↦ exp (-(b - d) * t) * area s b d w t) atTop (𝓝 (mass s b d w)) ∧
    Tendsto (fun t ↦ exp (-(b - d) * t) * size s b d w t) atTop (𝓝 ((b - d) * mass s b d w)) := by
  have hf : LocallyFinite s b d w := h.finite hq
  have ha : Tendsto (fun t ↦ exp (-(b - d) * t) * area s b d w t) atTop (𝓝 (mass s b d w)) := by
    apply ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi 0 h.residual_integrable tendsto_id)).congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    have he' : IntervalIntegrable (residual s b d (b - d) w) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (h.residual_integrable.mono_set Ioc_subset_Ioi_self)
    have hi' : IntervalIntegrable (fun x ↦ exp (-(b - d) * x) * (roots s x).ncard) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hi.mono_set Ioc_subset_Ioi_self)
    simp only [id_eq, hf.integrating_factor hg ht, ← intervalIntegral.integral_add hi' he']
    simp only [residual, mul_add]
  refine ⟨ha, ?_⟩
  simpa [scale] using h.size_limit hg hq hr 0 (L := mass s b d w) (K := 0)
    (by simpa [scale] using ha) (by simpa [scale] using hz)

/-- With positive total rate and growth exceeding a positive rate `r`, on the sufficient
event at the growth rate and `q > 0`, a finite root limit at `r` gives a finite population
limit at the growth rate. -/
public theorem Good.faster (h : Good b d q (b - d) s w) (hg : 0 < b + d) (hq : 0 < q)
    (hr : 0 < r) (hlt : r < b - d)
    (hi : Tendsto (fun t ↦ exp (-r * t) * (roots s t).ncard) atTop (𝓝 L)) :
    Tendsto (fun t ↦ exp (-(b - d) * t) * size s b d w t) atTop (𝓝 ((b - d) * mass s b d w)) := by
  have hf : LocallyFinite s b d w := h.finite hq
  obtain ⟨B, hb⟩ := root_bound hf hr hi
  have hδ := sub_pos.mpr hlt
  have he (t : ℝ) : exp (-(b - d) * t) * (roots s t).ncard =
      exp (-(b - d - r) * t) * (exp (-r * t) * (roots s t).ncard) := by
    rw [← mul_assoc, ← exp_add, show -(b - d - r) * t + -r * t = -(b - d) * t by ring]
  refine (h.dominant hg hq (hr.trans hlt) ?_ ?_).2
  · apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0).mul_const B).mono'
    · exact (Measurable.mul (by fun_prop) hf.mono_roots.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [he, norm_mul, norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb t (le_of_lt ht)) (exp_pos _).le
  · have ht := (tendsto_exp_neg_mul hδ).mul hi
    rw [zero_mul] at ht
    exact ht.congr (fun t ↦ (he t).symm)

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
