/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Approximate identities in `L¹` on the real line

After a change of variables, the error is a weighted integral of translation differences.
Tonelli bounds its `L¹` norm by the weighted norms of these differences.
Translation acts continuously on `L¹`, and the absolute value of the kernel supplies
an integrable dominator.
-/

open Filter MeasureTheory
open scoped Convolution ENNReal Topology

namespace MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

private lemma tendsto_eLpNorm_translate_sub {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => f (x - t) - f x) 1 volume) (𝓝 0) (𝓝 0) := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hfp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  let F : Lp ℂ 1 (volume : Measure ℝ) := hfp.toLp f
  have hcont : Continuous (fun t : ℝ => DomAddAct.mk (-t) +ᵥ F) :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hedist : (fun t : ℝ => edist (DomAddAct.mk (-t) +ᵥ F) F) =
      (fun t : ℝ => eLpNorm (fun x => f (x - t) - f x) 1 volume) := by
    funext t
    change edist (DomAddAct.mk (-t) +ᵥ hfp.toLp f) (hfp.toLp f) = _
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    change eLpNorm (fun x : ℝ => f (-t + x) - f x) 1 volume = _
    simp only [sub_eq_add_neg, add_comm (-t)]
  rw [← hedist]
  simpa only [neg_zero, DomAddAct.mk_zero, zero_vadd, edist_self] using
    (hcont.edist (continuous_const : Continuous fun _ : ℝ => F)).tendsto 0

private theorem scaled_convolution_apply (K : ℝ → ℝ) (f : ℝ → ℂ) {ε : ℝ}
    (hε : 0 < ε) (x : ℝ) :
    ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      ∫ y, K y • f (x - ε * y) := by
  let g : ℝ → ℂ := fun y => K y • f (x - ε * y)
  have h (y : ℝ) : (ε⁻¹ * K (y / ε)) • f (x - y) = ε⁻¹ • g (y * ε⁻¹) := by
    have hy : ε * (y * ε⁻¹) = y := by
      rw [mul_comm y ε⁻¹, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    simp only [g, hy, div_eq_mul_inv, smul_smul]
  simp_rw [convolution_lsmul, h]
  rw [integral_smul, Measure.integral_comp_mul_right, inv_inv, abs_of_pos hε,
    smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

private theorem scaledConvolution_bound {K : ℝ → ℝ} {f : ℝ → ℂ}
    (hKm : Measurable K) (hfm : Measurable f)
    (hK_int : ∫ y, K y = 1) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm
        (fun x => ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        1 volume ≤ ∫⁻ y, ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume := by
  have hK : Integrable K := Integrable.of_integral_ne_zero (by rw [hK_int]; exact one_ne_zero)
  let c : ℝ → ℂ := (fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let g : ℝ → ℝ → ℂ := fun x y => K y • (f (x - ε * y) - f x)
  have hgm : Measurable (Function.uncurry fun x y => ‖g x y‖ₑ) := by
    change Measurable (fun z : ℝ × ℝ => ‖K z.2 • (f (z.1 - ε * z.2) - f z.1)‖ₑ)
    fun_prop
  have hR : (∫⁻ x, ∫⁻ y, ‖g x y‖ₑ) =
      ∫⁻ y, ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume := by
    rw [lintegral_lintegral_swap hgm.aemeasurable]
    apply lintegral_congr
    intro y
    have hm : Measurable (fun x : ℝ => f (x - ε * y) - f x) := by fun_prop
    simp only [g, eNorm_smul, eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    exact lintegral_const_mul _ hm.eNorm
  -- An infinite right side is trivial; otherwise Tonelli makes the integrand integrable.
  by_cases hfin : (∫⁻ y, ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume) = ∞
  · rw [hfin]; exact le_top
  have hgu : Measurable (Function.uncurry g) := by
    change Measurable (fun z : ℝ × ℝ => K z.2 • (f (z.1 - ε * z.2) - f z.1))
    fun_prop
  have hgi : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod volume) := by
    refine ⟨hgu.aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖Function.uncurry g z‖ₑ ∂((volume : Measure ℝ).prod volume)) < ∞
    rw [lintegral_prod _ hgu.eNorm.aemeasurable]
    change (∫⁻ x, ∫⁻ y, ‖g x y‖ₑ) < ∞
    rw [hR]
    exact lt_top_iff_ne_top.2 hfin
  have hc : AEStronglyMeasurable c volume :=
    (show Measurable (fun y : ℝ => ε⁻¹ * K (y / ε)) by fun_prop).aestronglyMeasurable.convolution
      _ hfm.aestronglyMeasurable
  have heq : ∀ᵐ x ∂(volume : Measure ℝ), c x - f x = ∫ y, g x y := by
    filter_upwards [hgi.prod_right_ae] with x hx
    have hx' : Integrable (fun y => K y • f (x - ε * y)) := by
      refine (hx.add (hK.smul_const (f x))).congr (Eventually.of_forall fun y => ?_)
      simp [g, smul_sub]
    change ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x = _
    rw [scaled_convolution_apply K f hε x]
    simp only [g, smul_sub, integral_sub hx' (hK.smul_const (f x)), integral_smul_const, hK_int,
      one_smul]
  change eLpNorm (c - f) 1 volume ≤ _
  rw [eLpNorm_one_eq_lintegral_eNorm (hc.sub hfm.aestronglyMeasurable)]
  calc
    (∫⁻ x, ‖(c - f) x‖ₑ) ≤ ∫⁻ x, ∫⁻ y, ‖g x y‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [heq] with x hx
      change ‖c x - f x‖ₑ ≤ _
      rw [hx]
      exact eNorm_integral_le_lintegral_eNorm _
    _ = _ := hR

private theorem scaledConvolution_bound_tendsto {K : ℝ → ℝ} {f : ℝ → ℂ}
    (hK : Integrable K) (hf : Integrable f) :
    Tendsto (fun ε : ℝ => ∫⁻ y, ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
  -- Pass to measurable representatives; the integrand changes only on a null set.
  let K' := hK.aestronglyMeasurable.mk K
  let f' := hf.aestronglyMeasurable.mk f
  have hKa : K =ᵐ[volume] K' := hK.aestronglyMeasurable.ae_eq_mk
  have hfa : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hφ (t : ℝ) : eLpNorm (fun x => f (x - t) - f x) 1 volume =
      eLpNorm (fun x => f' (x - t) - f' x) 1 volume := by
    apply eLpNorm_congr_ae
    have h1 : (fun x => f (x - t)) =ᵐ[volume] (fun x => f' (x - t)) :=
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp hfa
    filter_upwards [h1, hfa] with x h1 h2
    change f (x - t) = f' (x - t) at h1
    rw [h1, h2]
  have hcongr : (fun ε : ℝ => ∫⁻ y, ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume) =
      (fun ε : ℝ => ∫⁻ y, ‖K' y‖ₑ * eLpNorm (fun x => f' (x - ε * y) - f' x) 1 volume) := by
    funext ε
    apply lintegral_congr_ae
    filter_upwards [hKa] with y hy
    rw [hy, hφ]
  rw [hcongr]
  suffices H : ∀ (K : ℝ → ℝ) (f : ℝ → ℂ), Measurable K → Measurable f → Integrable K →
      Integrable f →
      Tendsto (fun ε : ℝ => ∫⁻ y, ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume)
        (𝓝[>] 0) (𝓝 0) from
    H K' f' hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hK.congr hKa) (hf.congr hfa)
  intro K f hKm hfm hK hf
  let bound : ℝ → ℝ≥0∞ := fun y => ‖K y‖ₑ * (eLpNorm f 1 volume + eLpNorm f 1 volume)
  have hbound (t : ℝ) :
      eLpNorm (fun x => f (x - t) - f x) 1 volume ≤ eLpNorm f 1 volume + eLpNorm f 1 volume := by
    let ft := f ∘ (fun x : ℝ => x - t)
    have hmp : MeasurePreserving (fun x : ℝ => x - t) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-t)
    have hft : eLpNorm ft 1 volume = eLpNorm f 1 volume :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
    change eLpNorm (ft - f) 1 volume ≤ _
    calc
      _ ≤ eLpNorm ft 1 volume + eLpNorm f 1 volume := eLpNorm_sub_le le_rfl
      _ = _ := by rw [hft]
  have hlim (y : ℝ) :
      Tendsto (fun ε : ℝ => ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume)
        (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε * y) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => ε * y) := continuous_id.mul continuous_const
      simpa only [zero_mul] using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, Function.comp_apply] using
      ENNReal.Tendsto.const_mul ((tendsto_eLpNorm_translate_sub hf).comp h0)
        (Or.inr (by finiteness))
  have hmeas (ε : ℝ) :
      Measurable (fun y : ℝ => ‖K y‖ₑ * eLpNorm (fun x => f (x - ε * y) - f x) 1 volume) := by
    have h₁ : Measurable (fun z : ℝ × ℝ => f (z.2 - ε * z.1) - f z.2) := by fun_prop
    have h₂ (y : ℝ) : Measurable (fun x : ℝ => f (x - ε * y) - f x) := by fun_prop
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (h₂ _).aestronglyMeasurable]
    exact hKm.eNorm.mul h₁.eNorm.lintegral_prod_right'
  have hkf : (∫⁻ x, ‖K x‖ₑ) < ∞ := hK.hasFiniteIntegral
  have hff : eLpNorm f 1 volume < ∞ := (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top
  have hfin : (∫⁻ y, bound y) ≠ ∞ := by
    apply ne_of_lt
    rw [show (∫⁻ y, bound y) = (∫⁻ y, ‖K y‖ₑ) * (eLpNorm f 1 volume + eLpNorm f 1 volume) by
      exact lintegral_mul_const _ hKm.eNorm]
    exact ENNReal.mul_lt_top hkf (ENNReal.add_lt_top.2 ⟨hff, hff⟩)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (f := fun _ => 0)
    bound (Eventually.of_forall hmeas)
    (Eventually.of_forall fun t => Eventually.of_forall fun y =>
      mul_le_mul_of_nonneg_left (hbound (t * y)) zero_le)
    hfin (Eventually.of_forall hlim)
  simpa only [lintegral_zero] using h

private theorem dilate_quasiMeasurePreserving {ε : ℝ} (hε : ε ≠ 0) :
    QuasiMeasurePreserving (fun y : ℝ => y / ε) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  have hmap : Measure.map (fun y : ℝ => y / ε) volume =
      ENNReal.ofReal |((ε⁻¹ : ℝ) ^ Module.finrank ℝ ℝ)⁻¹| • volume := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      (Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hε))
  rw [hmap]
  exact Measure.smul_absolutelyContinuous

private theorem scaledConvolution_norm_congr_ae {K K' : ℝ → ℝ} {f f' : ℝ → ℂ}
    (hK : K =ᵐ[volume] K') (hf : f =ᵐ[volume] f') {ε : ℝ} :
    eLpNorm
        (fun x => ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        1 volume =
      eLpNorm
        (fun x =>
          ((fun y => ε⁻¹ * K' (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f') x - f' x)
        1 volume := by
  rcases eq_or_ne ε 0 with rfl | hε
  · have h0 (k : ℝ → ℝ) : (fun y : ℝ => (0 : ℝ)⁻¹ * k (y / 0)) = 0 := by
      funext y; simp
    simp only [h0, zero_convolution, Pi.zero_apply, zero_sub]
    apply eLpNorm_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  have hscaled : (fun y => ε⁻¹ * K (y / ε)) =ᵐ[volume] (fun y => ε⁻¹ * K' (y / ε)) := by
    filter_upwards [hK.comp_tendsto (dilate_quasiMeasurePreserving hε).tendsto_ae] with x hx
    change K (x / ε) = K' (x / ε) at hx
    exact congrArg (ε⁻¹ * ·) hx
  have hg := convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ) hscaled hf
  simp only [hg]
  apply eLpNorm_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

private theorem scaledConvolution_limit_of_translate
    {K : ℝ → ℝ} (hK_int : ∫ x, K x = 1) {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun ε : ℝ => eLpNorm
        (fun x => ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        1 volume) (𝓝[>] 0) (𝓝 0) := by
  have hK : Integrable K := Integrable.of_integral_ne_zero (by rw [hK_int]; exact one_ne_zero)
  let K' := hK.aestronglyMeasurable.mk K
  let f' := hf.aestronglyMeasurable.mk f
  have hKa : K =ᵐ[volume] K' := hK.aestronglyMeasurable.ae_eq_mk
  have hfa : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hKm : Measurable K' := hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hKi : Integrable K' := hK.congr hKa
  have hfi : Integrable f' := hf.congr hfa
  have hmass : ∫ y, K' y = 1 := (integral_congr_ae hKa).symm.trans hK_int
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (scaledConvolution_bound_tendsto hKi hfi)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [he] with ε hε
  rw [scaledConvolution_norm_congr_ae hKa hfa]
  exact scaledConvolution_bound hKm hfm hmass hε

/-- **Approximate identity in `L¹(ℝ)`** (FourierAnalysis notes, Section 1, Theorem 4). If the
real-valued `K` has `∫ K = 1` and `K_ε(x) = ε⁻¹ K(x / ε)`, then `‖K_ε * f - f‖₁ → 0` as
`ε → 0⁺` for every complex-valued `f ∈ L¹(ℝ)`. The integral of a non-integrable function is
taken to be `0`, so `∫ K = 1` already forces `K ∈ L¹(ℝ)`, the setting of the cited theorem. -/
public theorem tendsto_eLpNorm_convolution_rescale_sub {K : ℝ → ℝ}
    (hK_int : ∫ x, K x = 1) {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun ε : ℝ => eLpNorm
        (fun x => ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        1 volume) (𝓝[>] 0) (𝓝 0) := by
  exact scaledConvolution_limit_of_translate hK_int hf

end MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted
