/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Distribution.SokhotskiPlemeljBoundaryValues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Feynman's positive-frequency delta function on the real line -/

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace WantedExt.Physics

open MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistributionWanted
open MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

/-- Feynman's `δ₊`, the boundary distribution `uMinus = (x - i0)⁻¹` scaled by `1 / (π i)`: on
every complex-valued Schwartz function `φ` on `ℝ`,
`δ₊(φ) = lim_{ε → 0⁺} (π i)⁻¹ ∫ φ(x) / (x - i ε) dx`. It is a tempered distribution, so it is
continuous and complex-linear in `φ`. -/
@[expose] public noncomputable def feynmanDeltaPlus : TemperedDistribution ℝ ℂ :=
  ((Real.pi : ℂ) * Complex.I)⁻¹ • uMinus

-- After removing the Cauchy density, the real part of the correction is bounded and odd.
private noncomputable def cutoffRemainder (t : ℝ) : ℝ :=
  if 1 ≤ |t| then -t⁻¹ else t

private lemma abs_cutoffRemainder_le (t : ℝ) : |cutoffRemainder t| ≤ 1 := by
  unfold cutoffRemainder
  split_ifs with h
  · simpa only [abs_neg, abs_inv] using inv_le_one_of_one_le₀ h
  · exact le_of_not_ge h

-- The rescaled difference of the Cauchy kernel and the symmetric cutoff kernel.
private noncomputable def correction (t : ℝ) : ℂ :=
  ((1 + t ^ 2)⁻¹ : ℝ) * ((cutoffRemainder t : ℂ) + Complex.I)

private lemma correction_integrable : Integrable correction := by
  have hm : Measurable cutoffRemainder :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      (by fun_prop) measurable_id
  apply (integrable_inv_one_add_sq.mul_const 2).mono' (by unfold correction; fun_prop)
  apply ae_of_all _ fun t => ?_
  have h : ‖(cutoffRemainder t : ℂ) + Complex.I‖ ≤ 2 := by
    calc
      _ ≤ ‖(cutoffRemainder t : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_cutoffRemainder_le t]
  simpa only [correction, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)] using
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)

-- Reflection cancels the real part; the remaining Cauchy density integrates to π.
private lemma integral_correction : ∫ t, correction t = (π : ℂ) * Complex.I := by
  have hp (t : ℝ) : correction t + correction (-t) =
      ((1 + t ^ 2)⁻¹ : ℝ) * (2 * Complex.I : ℂ) := by
    simp only [correction, cutoffRemainder, abs_neg, neg_sq, inv_neg, neg_neg]
    split_ifs <;> push_cast <;> ring
  have h := integral_add correction_integrable
    ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable correction_integrable)
  change (∫ t : ℝ, correction t + correction (-t)) = _ at h
  simp_rw [hp] at h
  change (∫ t : ℝ, ((1 + t ^ 2)⁻¹ : ℝ) * (2 * Complex.I : ℂ)) =
    (∫ t, correction t) + ∫ t : ℝ, correction (-t) at h
  rw [integral_mul_const, integral_complex_ofReal, integral_univ_inv_one_add_sq,
    integral_neg_eq_self] at h
  linear_combination -h / 2

private lemma correction_eq (t : ℝ) : correction t =
    ((t : ℂ) - Complex.I)⁻¹ - (if 1 ≤ |t| then (t : ℂ)⁻¹ else 0) := by
  have hn : (t : ℂ) - Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have hd : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0)
  unfold correction cutoffRemainder
  split_ifs with ht
  · have ht' : (t : ℂ) ≠ 0 := by
      exact_mod_cast (show t ≠ 0 by rintro rfl; norm_num at ht)
    push_cast
    field_simp
    linear_combination -(t : ℂ) * Complex.I_sq
  · push_cast
    field_simp
    linear_combination -Complex.I_sq

private lemma trunc_integrable (φ : SchwartzMap ℝ ℂ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => φ x / (x : ℂ)) {x : ℝ | ε ≤ |x|} := by
  apply (φ.integrable.norm.div_const ε).integrableOn.mono'
    (φ.continuous.measurable.div Complex.continuous_ofReal.measurable).aestronglyMeasurable
  have hs : MeasurableSet {x : ℝ | ε ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  change ‖φ x / (x : ℂ)‖ ≤ ‖φ x‖ / ε
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hε hx

-- Subtract before rescaling: neither undamped kernel alone is integrable at both ends.
private lemma regularized_sub_trunc (φ : SchwartzMap ℝ ℂ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, ((x : ℂ) - ε * Complex.I)⁻¹ * φ x) -
      (∫ x : ℝ in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)) = ∫ t, correction t * φ (ε * t) := by
  let s := {x : ℝ | ε ≤ |x|}
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
  let g (x : ℝ) := ((x : ℂ) - ε * Complex.I)⁻¹ * φ x - s.indicator (fun y : ℝ => φ y / (y : ℂ)) x
  have hi : Integrable (fun x : ℝ => ((x : ℂ) - ε * Complex.I)⁻¹ * φ x) := by
    apply (φ.integrable.norm.const_mul ε⁻¹).mono' (by fun_prop)
    apply ae_of_all _ fun x => ?_
    rw [norm_mul, norm_inv]
    have h : ε ≤ ‖(x : ℂ) - ε * Complex.I‖ := by
      simpa [Complex.mul_im, abs_of_pos hε] using Complex.abs_im_le_norm ((x : ℂ) - ε * Complex.I)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε h) (norm_nonneg _)
  rw [← integral_indicator hs, ← integral_sub hi ((trunc_integrable φ hε).integrable_indicator hs)]
  change (∫ x, g x) = _
  have hscale := Measure.integral_comp_mul_left g ε
  rw [abs_of_pos (inv_pos.mpr hε)] at hscale
  calc
    _ = ε • ∫ t : ℝ, g (ε * t) := by rw [hscale, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      have he : ε * t ∈ s ↔ 1 ≤ |t| := by
        change ε ≤ |ε * t| ↔ _
        rw [abs_mul, abs_of_pos hε, ← mul_one ε, mul_assoc]
        simp [hε]
      have he' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      dsimp [g]
      rw [correction_eq, Complex.ofReal_mul, ← mul_sub]
      by_cases ht : 1 ≤ |t|
      · rw [indicator_of_mem (he.mpr ht), ite_eq_left ht, Complex.ofReal_mul]
        simp only [mul_inv_rev, div_eq_mul_inv]
        field_simp
      · rw [indicator_of_notMem (fun h => ht (he.mp h)), ite_eq_right ht, sub_zero, sub_zero]
        rw [mul_inv_rev]
        field_simp

private lemma correction_limit (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ t, correction t * φ (ε * t)) (𝓝[>] 0)
      (𝓝 ((π : ℂ) * Complex.I * φ 0)) := by
  rw [← integral_correction, ← integral_mul_const]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖correction t‖ * SchwartzMap.seminorm ℝ 0 0 φ)
  · exact .of_forall fun ε => correction_integrable.aestronglyMeasurable.mul
      (φ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact .of_forall fun ε => ae_of_all _ fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (norm_nonneg _)
  · exact correction_integrable.norm.mul_const _
  · apply ae_of_all
    intro t
    have hc : ContinuousAt (fun ε : ℝ => correction t * φ (ε * t)) 0 := by fun_prop
    simpa using hc.continuousWithinAt.tendsto (s := Ioi 0)

-- The real and imaginary symmetric truncations converge to the two chosen real limits.
private lemma principalValue_limit (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
      (𝓝[>] 0) (𝓝 (principalValuePairing φ)) := by
  let L := MathlibExt.Analysis.Distribution.CauchyPrincipalValueWanted.cauchyPrincipalValue_exists
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Classical.choose_spec (L (φ.postcompCLM Complex.reCLM)))
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Classical.choose_spec (L (φ.postcompCLM Complex.imCLM)))
  apply (hr.add (hi.const_mul Complex.I)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := setIntegral_re_add_im (trunc_integrable φ hε)
  change ((∫ x in {x : ℝ | ε ≤ |x|}, (φ x / (x : ℂ)).re : ℝ) : ℂ) +
    ((∫ x in {x : ℝ | ε ≤ |x|}, (φ x / (x : ℂ)).im : ℝ) : ℂ) * Complex.I = _ at h
  simpa only [Function.comp_apply, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.div_ofReal_re, Complex.div_ofReal_im, mul_comm Complex.I] using h

-- In angular frequency the Schwartz transform is evaluated at ω/(2π).
private noncomputable def angularTransform (φ : SchwartzMap ℝ ℂ) (ω : ℝ) : ℂ :=
  𝓕 φ ((2 * π)⁻¹ * ω)

private lemma angularTransform_eq (φ : SchwartzMap ℝ ℂ) (ω : ℝ) :
    angularTransform φ ω = ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * φ x := by
  rw [angularTransform, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext x
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma angularTransform_damping_limit (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ ω : ℝ in Ioi 0, (Real.exp (-ε * ω) : ℂ) * angularTransform φ ω)
      (𝓝[>] 0) (𝓝 (∫ ω : ℝ in Ioi 0, angularTransform φ ω)) := by
  have hsp : Integrable (angularTransform φ) := (𝓕 φ).integrable.comp_mul_left' (by positivity)
  have hc : Continuous (angularTransform φ) :=
    (𝓕 φ).continuous.comp (continuous_const.mul continuous_id)
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖angularTransform φ ω‖)
  · exact .of_forall fun ε => (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with ω hω
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hε)) (le_of_lt hω)))
  · exact hsp.norm.integrableOn
  · apply ae_of_all
    intro ω
    have h : ContinuousAt (fun ε : ℝ => (Real.exp (-ε * ω) : ℂ) * angularTransform φ ω) 0 := by
      fun_prop
    simpa using h.continuousWithinAt.tendsto (s := Ioi 0)

-- Integrate the damped angular kernel first in frequency, using Fubini.
private lemma angularTransform_laplace (φ : SchwartzMap ℝ ℂ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω : ℝ in Ioi 0, (Real.exp (-ε * ω) : ℂ) * angularTransform φ ω) =
      -Complex.I * ∫ x : ℝ, ((x : ℂ) - ε * Complex.I)⁻¹ * φ x := by
  let a (x : ℝ) : ℂ := -(ε : ℂ) - Complex.I * x
  have ha (x : ℝ) : (a x).re = -ε := by simp [a, Complex.mul_re]
  have hprod : Integrable (Function.uncurry (fun (ω x : ℝ) => Complex.exp (a x * ω) * φ x))
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mul_prod φ.integrable.norm).mono'
      (by dsimp [Function.uncurry, a]; fun_prop)
    exact ae_of_all _ fun ⟨ω, x⟩ => by
      simp [Function.uncurry, Complex.norm_exp, Complex.mul_re, ha]
  have hexp (ω x : ℝ) : (Real.exp (-ε * ω) : ℂ) * Complex.exp (-Complex.I * ω * x) =
      Complex.exp (a x * ω) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [a]
    push_cast
    ring
  calc
    _ = ∫ ω : ℝ in Ioi 0, ∫ x : ℝ, Complex.exp (a x * ω) * φ x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro ω _
      dsimp only
      rw [angularTransform_eq, ← integral_const_mul]
      simp only [← mul_assoc, hexp]
    _ = ∫ x : ℝ, ∫ ω : ℝ in Ioi 0, Complex.exp (a x * ω) * φ x := integral_integral_swap hprod
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [integral_mul_const,
        integral_exp_mul_complex_Ioi (by simpa only [ha] using neg_lt_zero.mpr hε)]
      have heq : a x = -Complex.I * ((x : ℂ) - ε * Complex.I) := by
        dsimp [a]
        linear_combination -(ε : ℂ) * Complex.I_sq
      simp [heq, mul_inv_rev, Complex.inv_I, mul_assoc, mul_comm, mul_left_comm]

/-- **Principal-value and positive-frequency forms of Feynman's δ₊.** On every complex-valued
Schwartz function `φ` on `ℝ`, `feynmanDeltaPlus φ` is the boundary value
`lim_{ε → 0⁺} (π i)⁻¹ ∫ (x - i ε)⁻¹ φ(x) dx`. The complex principal value
`principalValuePairing φ` is the limit of the symmetric truncations of `φ(x) / x`, and
`δ₊(φ) = φ(0) + (π i)⁻¹ p.v. ∫ φ(x) / x dx`.
With the angular-frequency convention `φ̂(ω) = ∫ exp(-i ω x) φ(x) dx`, one also has
`δ₊(φ) = π⁻¹ ∫₀^∞ φ̂(ω) dω`. All integrals use Lebesgue measure and both limits are
right-sided at zero. The positive-frequency integral uses the explicit angular kernel,
corresponding to Mathlib's Fourier transform at `ω / (2 * π)`.

Source: R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76
(1949), 769–789, §2, Eq. (3), p. 772. https://doi.org/10.1103/PhysRev.76.769 -/
public theorem feynman_positive_frequency_delta (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ((Real.pi : ℂ) * Complex.I)⁻¹ * uMinusEps ε φ)
      (nhdsWithin 0 (Ioi 0)) (nhds (feynmanDeltaPlus φ)) ∧
    Tendsto (fun ε : ℝ => ∫ x : ℝ in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ) ∂volume)
      (nhdsWithin 0 (Ioi 0)) (nhds (principalValuePairing φ)) ∧
    feynmanDeltaPlus φ = TemperedDistribution.delta (0 : ℝ) φ +
      ((Real.pi : ℂ) * Complex.I)⁻¹ * principalValuePairing φ ∧
    feynmanDeltaPlus φ = (Real.pi : ℂ)⁻¹ *
      ∫ ω : ℝ in Ioi 0,
        (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * φ x ∂volume) ∂volume := by
  have hminus : Tendsto (fun ε : ℝ => uMinusEps ε φ) (𝓝[>] 0) (𝓝 (uMinus φ)) :=
    (Classical.choose_spec (Classical.choose_spec
      exists_temperedDistribution_tendsto_inv_add_mul_I.2)).2 φ
  have hpv := principalValue_limit φ
  refine ⟨hminus.const_mul _, hpv, ?_, ?_⟩
  · have hdiff := (hminus.sub hpv).congr' (f₂ := fun ε => ∫ t, correction t * φ (ε * t)) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε using regularized_sub_trunc φ hε)
    have hjump := tendsto_nhds_unique hdiff (correction_limit φ)
    change ((π : ℂ) * Complex.I)⁻¹ * uMinus φ = _
    rw [TemperedDistribution.delta_apply, sub_eq_iff_eq_add.mp hjump, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]
  · have hfreq := (hminus.const_mul (-Complex.I)).congr'
      (f₂ := fun ε => ∫ ω : ℝ in Ioi 0, (Real.exp (-ε * ω) : ℂ) * angularTransform φ ω) (by
        filter_upwards [self_mem_nhdsWithin] with ε hε using (angularTransform_laplace φ hε).symm)
    have heq := tendsto_nhds_unique (angularTransform_damping_limit φ) hfreq
    change ((π : ℂ) * Complex.I)⁻¹ * uMinus φ = _
    simp_rw [← angularTransform_eq]
    rw [heq]
    simp [Complex.inv_I, mul_left_comm, mul_comm, mul_assoc]

end WantedExt.Physics
