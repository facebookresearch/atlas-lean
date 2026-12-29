/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Analysis.Fourier.AiryKatoSmoothingIdentity

/-!
# Truncation in the Fourier mean square

For integrable, square-integrable functions `f,g : ℝ → ℂ`, the integrated squared distance
between `f` and the inverse Fourier transform of `g` equals that between the Fourier transform
of `f` and `g`. For real `M > 0` and `B`, suppose `‖𝓕 f t‖ ≤ B/|t|` for every `|t| ≥ M`.
Inverting the transform of `f` truncated to `[-M,M]` then gives an integrated squared error
of at most `2B²/M`.
-/

open MeasureTheory Set
open scoped FourierTransform ComplexInnerProductSpace
open MathlibExt.Analysis.Fourier.AiryKatoSmoothingIdentityWanted

namespace Real

/-- Plancherel for the inverse integral transform of an integrable `L²` function on `ℝ`. -/
public theorem fourierInv_plancherel {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    MemLp (𝓕⁻ g) 2 ∧ (∫ x, ‖𝓕⁻ g x‖ ^ 2) = ∫ t, ‖g t‖ ^ 2 := by
  rw [fourierInv_eq_fourier_comp_neg]
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h₁ := (memLp_one_iff_integrable.mpr hg).comp_measurePreserving hn
  obtain ⟨hm, he⟩ := fourier_plancherel (memLp_one_iff_integrable.mp h₁)
    (hg₂.comp_measurePreserving hn)
  exact ⟨hm, he.trans (integral_neg_eq_self (fun t => ‖g t‖ ^ 2) volume)⟩

private lemma integral_sub_sq {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, ‖f x - g x‖ ^ 2) = (∫ x, ‖f x‖ ^ 2) -
      2 * RCLike.re (∫ x, ⟪f x, g x⟫) + ∫ x, ‖g x‖ ^ 2 := by
  have hi : Integrable (fun x => ⟪f x, g x⟫) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h k using by simp [h, k]
  have h₁ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  simp_rw [norm_sub_sq (𝕜 := ℂ)]
  have hs : Integrable (fun x => ‖f x‖ ^ 2 - 2 * RCLike.re ⟪f x, g x⟫) :=
    h₁.sub (hi.re.const_mul 2)
  rw [integral_add hs h₂, integral_sub h₁ (hi.re.const_mul 2),
    integral_const_mul, integral_re hi]

/-- For integrable `L²` functions `f, g` on the real line the mean square distance from
`f` to the inverse transform of `g` equals that from the transform of `f` to `g`. -/
public theorem integral_norm_sub_fourierInv_sq {f g : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hg : Integrable g) (hg₂ : MemLp g 2) :
    (∫ x, ‖f x - 𝓕⁻ g x‖ ^ 2) = ∫ t, ‖𝓕 f t - g t‖ ^ 2 := by
  obtain ⟨hm, he⟩ := fourier_plancherel hf hf₂
  obtain ⟨hm', he'⟩ := fourierInv_plancherel hg hg₂
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (L := innerₗ ℝ)
    (innerSL ℂ (E := ℂ)) continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf hg
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    exact LinearMap.ext fun x => LinearMap.ext fun y => real_inner_comm x y
  rw [hflip] at h
  change (∫ t, ⟪𝓕 f t, g t⟫) = ∫ x, ⟪f x, 𝓕⁻ g x⟫ at h
  rw [integral_sub_sq hf₂ hm', integral_sub_sq hm hg₂, he, he', h]

/-- Truncating the integral transform of an integrable `L²` function to `[-M,M]`, for
`M > 0`, costs at most `2B²/M` in integrated squared error if the tails are bounded by
`B / |t|`. -/
public theorem integral_norm_sub_fourierInv_indicator_sq_le {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) {M B : ℝ} (hM : 0 < M)
    (hb : ∀ t : ℝ, M ≤ |t| → ‖𝓕 f t‖ ≤ B / |t|) :
    (∫ x, ‖f x - 𝓕⁻ ((Icc (-M) M).indicator (𝓕 f)) x‖ ^ 2) ≤ 2 * B ^ 2 / M := by
  have hc : Continuous (𝓕 f) := by
    rw [← fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  rw [integral_norm_sub_fourierInv_sq (g := (Icc (-M) M).indicator (𝓕 f)) hf hf₂
    (hc.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc)
    ((fourier_plancherel hf hf₂).1.indicator measurableSet_Icc.nullMeasurableSet)]
  let q := (Ioi M).indicator (fun t => B ^ 2 * t ^ (-2 : ℝ))
  have hq : Integrable q := IntegrableOn.integrable_indicator
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM).const_mul (B ^ 2))
    measurableSet_Ioi
  have hneg : Integrable (fun t => q (-t)) := memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hq).comp_measurePreserving
      (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have hval : (∫ t, q t) = B ^ 2 / M := by
    dsimp [q]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hM]
    norm_num [Real.rpow_neg hM.le, div_eq_mul_inv]
  have hq0 (t : ℝ) : 0 ≤ q t := by
    by_cases ht : t ∈ Ioi M
    · rw [show q t = _ from indicator_of_mem ht _]
      have := hM.trans ht
      positivity
    · simp [q, ht]
  calc
    _ ≤ ∫ t, q t + q (-t) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => sq_nonneg _)
        (hq.add hneg)
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      by_cases ht : t ∈ Icc (-M) M
      · rw [indicator_of_mem ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact add_nonneg (hq0 _) (hq0 _)
      rw [indicator_of_notMem ht, sub_zero]
      have h : M < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
      have hq' : ‖𝓕 f t‖ ^ 2 ≤ q |t| := by
        dsimp [q]
        rw [indicator_of_mem (show |t| ∈ Ioi M from h), Real.rpow_neg (abs_nonneg t),
          Real.rpow_two, ← div_eq_mul_inv, ← div_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb t h.le) _
      rcases le_total 0 t with ht' | ht'
      · rw [abs_of_nonneg ht'] at hq'
        exact hq'.trans (le_add_of_nonneg_right (hq0 _))
      · rw [abs_of_nonpos ht'] at hq'
        exact hq'.trans (le_add_of_nonneg_left (hq0 _))
    _ = _ := by rw [integral_add hq hneg, integral_neg_eq_self q, hval]; ring

end Real
