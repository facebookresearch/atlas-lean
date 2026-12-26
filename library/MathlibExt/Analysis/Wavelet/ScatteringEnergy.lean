/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Wavelet.Scattering1D
import MathlibExt.Analysis.Fourier.Scaling
import Mathlib.Analysis.Fourier.Convolution
import MathlibExt.Analysis.Fourier.HausdorffYoungSchwartz
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Fourier energy of the one-dimensional windowed scattering transform

The dyadic partition splits the energy of a real signal between its low-pass output and its
children. At increasing depth, modulation of a nonnegative comparison kernel shows that the
propagated energy vanishes on each compact frequency interval. Averaging translation differences
controls the complementary frequencies uniformly in depth. Together these estimates exhaust the
input energy on finite paths. Nonexpansiveness extends the identity from `L¹ ∩ L²` to real `L²`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped FourierTransform ENNReal Topology

namespace MathlibExt.Analysis.Wavelet.ScatteringWanted

open MathlibExt.Analysis.Wavelet.Scattering1D MathlibExt.Analysis.Wavelet.ScatteringCascade

private theorem integrable_of_cubic_decay {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C / (1 + |x|) ^ 3) : Integrable f := by
  have hd : (Module.finrank ℝ ℝ : ℝ) < 3 := by simp
  have h := (integrable_one_add_norm (μ := (volume : Measure ℝ)) hd).const_mul C
  refine h.mono' hf.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |x|), div_eq_mul_inv] using hC x

private theorem kernels_integrable {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) :
    Integrable ψ ∧ Integrable φ := by
  obtain ⟨_, _, hp, hq, ⟨C, hC⟩, _⟩ := hw
  constructor
  · exact integrable_of_cubic_decay hp.continuous (C := C) fun x ↦ by
      simpa using (hC 0 (by decide) x).1
  · exact integrable_of_cubic_decay hq.continuous (C := C) fun x ↦ by
      simpa using (hC 0 (by decide) x).2

private theorem dilate_integrable {f : ℝ → ℂ} (hf : Integrable f) (j : ℤ) :
    Integrable (dilate f j) :=
  (hf.comp_mul_left' (by positivity : (2 : ℝ) ^ j ≠ 0)).const_mul _

private theorem fourier_dilate (f : ℝ → ℂ) (j : ℤ) (ξ : ℝ) :
    𝓕 (dilate f j) ξ = 𝓕 f ((2 : ℝ) ^ (-j) * ξ) := by
  have hs (a : ℂ) (u : ℝ → ℂ) : 𝓕 (fun x ↦ a * u x) ξ = a * 𝓕 u ξ :=
    congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) u a) ξ
  unfold dilate
  rw [hs _ (fun x ↦ f ((2 : ℝ) ^ j * x)),
    Real.fourier_comp_mul_left_of_pos _ (by positivity : (0 : ℝ) < 2 ^ j)]
  simp [smul_eq_mul, zpow_neg, div_eq_mul_inv, mul_comm ξ,
    zpow_ne_zero j (by norm_num : (2 : ℂ) ≠ 0)]

private noncomputable def band (ψ : ℝ → ℂ) (ω : ℝ) (j : ℤ) : ℝ :=
  ‖angularFourier ψ ((2 : ℝ) ^ (-j) * ω)‖ ^ 2 +
    ‖angularFourier ψ (-((2 : ℝ) ^ (-j) * ω))‖ ^ 2

private def lowIndices (J : ℤ) : ℕ ≃ {j : ℤ // ¬ -J < j} where
  toFun n := ⟨-J - n, by omega⟩
  invFun j := (-J - j.val).toNat
  left_inv n := by dsimp; omega
  right_inv j := by apply Subtype.ext; dsimp; have := j.property; omega

private theorem dyadic_partition {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ) :
    ∀ᵐ ω : ℝ, Summable (band ψ ω) ∧
      ‖angularFourier φ ((2 : ℝ) ^ J * ω)‖ ^ 2 +
        (1 / 2 : ℝ) * ∑' j : {j : ℤ // -J < j}, band ψ ω j = 1 := by
  have hq : QuasiMeasurePreserving (fun ω : ℝ ↦ (2 : ℝ) ^ J * ω) volume volume := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left (by positivity : (2 : ℝ) ^ J ≠ 0)]
    exact Measure.smul_absolutelyContinuous
  have hp := hw.2.2.2.2.2
  filter_upwards [hp, hq.tendsto_ae hp] with ω h₁ h₂
  have h₁i : (1 / 2 : ℝ) * (∑' j, band ψ ω j) = 1 := h₁.1
  have hs : Summable (band ψ ω) := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn, mul_zero] at h₁i
    exact zero_ne_one h₁i
  refine ⟨hs, ?_⟩
  have hsplit : (∑' j : {j : ℤ // -J < j}, band ψ ω j) +
      (∑' j : {j : ℤ // ¬ -J < j}, band ψ ω j) = ∑' j, band ψ ω j :=
    hs.tsum_subtype_add_tsum_subtype_compl {j | -J < j}
  have hlo := (lowIndices J).tsum_eq (fun j ↦ band ψ ω j.val)
  have harg (n : ℕ) : (2 : ℝ) ^ (-(-J - (n : ℤ))) * ω = 2 ^ n * (2 ^ J * ω) := by
    rw [show -(-J - (n : ℤ)) = (n : ℤ) + J by ring, zpow_add₀ (by norm_num), zpow_natCast,
      mul_assoc]
  have hφ : ‖angularFourier φ ((2 : ℝ) ^ J * ω)‖ ^ 2 =
      (1 / 2 : ℝ) * ∑' j : {j : ℤ // ¬ -J < j}, band ψ ω j := by
    rw [← hlo]
    simpa only [lowIndices, Equiv.coe_fn_mk, band, harg] using h₂.2
  linarith

-- The pointwise modulus comparison holds for every phase of modulus one. At frequencies
-- shifted by the modulation this is the inequality underlying Mallat's Lemma 2.7.
private theorem norm_modulated_convolution_le (h : ℝ → ℂ) (r : ℝ → ℝ) (phase : ℝ → ℂ)
    (hr : ∀ u, 0 ≤ r u) (hm : ∀ u, ‖phase u‖ = 1) (x : ℝ) :
    ‖convolution h (fun u ↦ phase u * (r u : ℂ)) (ContinuousLinearMap.lsmul ℂ ℂ) volume x‖ ≤
      ∫ y, ‖h y‖ * r (x - y) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with y
  simp [hm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr _)]

private noncomputable def energy (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ 2

private noncomputable def weight (k : ℝ → ℂ) (ξ : ℝ) : ℝ≥0∞ := ‖𝓕 k ξ‖ₑ ^ 2

private noncomputable abbrev cv (f k : ℝ → ℂ) : ℝ → ℂ :=
  convolution f k (ContinuousLinearMap.lsmul ℂ ℂ) volume

private theorem weight_eq (k : ℝ → ℂ) (ξ : ℝ) :
    weight k ξ = ENNReal.ofReal (‖𝓕 k ξ‖ ^ 2) := by
  rw [weight, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem weight_measurable {k : ℝ → ℂ} (hk : Integrable k) : Measurable (weight k) := by
  have hc : Continuous (𝓕 k) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hk
  exact hc.measurable.eNorm.pow_const _

private theorem weight_even {f : ℝ → ℂ} (hf : ∀ x, (f x).im = 0) (ξ : ℝ) :
    weight f (-ξ) = weight f ξ := by
  have hconj : 𝓕 f (-ξ) = (starRingEnd ℂ) (𝓕 f ξ) := by
    simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul, ← integral_conj]
    congr 1
    ext x
    have hfx : (starRingEnd ℂ) (f x) = f x := Complex.ext (by simp) (by simp [hf])
    simp only [map_mul, hfx, mul_neg, neg_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      Complex.conj_conj]
  simp [weight_eq, hconj]

private theorem conv_bound {f k : ℝ → ℂ} (hf : MemLp f 2) (hk : Integrable k) :
    eLpNorm (cv f k) 2 volume ≤ eLpNorm f 2 volume * eLpNorm k 1 volume := by
  have hn (x : ℝ) : ‖cv f k x‖ ≤ convolution (fun y ↦ ‖f y‖) (fun y ↦ ‖k y‖)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with y
    simp
  have hy := YoungConvolution.eLpNorm_convolution_le hf.norm.aestronglyMeasurable
    hk.norm.aestronglyMeasurable (p := 2) (q := 1) (r := 2) (by norm_num) le_rfl
    (by norm_num) (by norm_num)
  norm_num at hy
  have hm : AEStronglyMeasurable (cv f k) volume :=
    hf.aestronglyMeasurable.convolution _ hk.aestronglyMeasurable
  refine (eLpNorm_mono hm (fun x ↦ (hn x).trans (Real.le_norm_self _))).trans ?_
  simpa only [eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hk.aestronglyMeasurable]
    using hy

private theorem conv_memLp {f k : ℝ → ℂ} (hf : MemLp f 2) (hk : Integrable k) :
    MemLp (cv f k) 2 :=
  (conv_bound hf hk).trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top
    (memLp_one_iff_integrable.mpr hk).eLpNorm_lt_top)

private theorem energy_as_norm {f : ℝ → ℂ} (hf : MemLp f 2) :
    energy f = ‖hf.toLp f‖ₑ ^ 2 := by
  rw [Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    hf.aestronglyMeasurable, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num [energy, ENNReal.rpow_two]

private theorem energy_fourier {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2) :
    (∫⁻ ξ, weight f ξ) = energy f := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf.toLp f)
  have he : (∫⁻ ξ, weight f ξ) = energy F := by
    apply lintegral_congr_ae
    filter_upwards [MathlibExt.Analysis.Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 hi hf]
      with ξ hξ
    simp only [weight, F, hξ]
  rw [he, energy_as_norm (Lp.memLp F), Lp.toLp_coeFn, energy_as_norm hf]
  congr 1
  simp [F, ← ofReal_norm, Lp.norm_fourier_eq]

private theorem energy_cv {f k : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2)
    (hk : Integrable k) : energy (cv f k) = ∫⁻ ξ, weight f ξ * weight k ξ := by
  rw [← energy_fourier (hi.integrable_convolution _ hk) (conv_memLp hf hk)]
  apply lintegral_congr
  intro ξ
  have h : 𝓕 (cv f k) ξ = 𝓕 f ξ * 𝓕 k ξ := Real.fourier_mul_convolution_eq hi hk ξ
  simp [weight, h, mul_pow]

private theorem weight_partition {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ) :
    ∀ᵐ ξ : ℝ, weight (lowPass φ J) ξ + (2 : ℝ≥0∞)⁻¹ *
      ∑' j : {j : ℤ // -J < j}, (weight (dilate ψ j) ξ + weight (dilate ψ j) (-ξ)) = 1 := by
  have hq : QuasiMeasurePreserving (fun ξ : ℝ ↦ 2 * Real.pi * ξ) volume volume := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hq.tendsto_ae (dyadic_partition hw J)] with ξ hξ
  have he (j : ℤ) : angularFourier ψ ((2 : ℝ) ^ (-j) * (2 * Real.pi * ξ)) =
      𝓕 (dilate ψ j) ξ := by
    rw [angularFourier, fourier_dilate]
    field_simp
  have he' (j : ℤ) : angularFourier ψ (-((2 : ℝ) ^ (-j) * (2 * Real.pi * ξ))) =
      𝓕 (dilate ψ j) (-ξ) := by
    rw [angularFourier, fourier_dilate]
    field_simp
  have hl : angularFourier φ ((2 : ℝ) ^ J * (2 * Real.pi * ξ)) = 𝓕 (lowPass φ J) ξ := by
    change _ = 𝓕 (dilate φ (-J)) ξ
    rw [angularFourier, fourier_dilate, neg_neg]
    field_simp
  have hn (j : ℤ) : 0 ≤ band ψ (2 * Real.pi * ξ) j := by unfold band; positivity
  have hs : Summable (fun j : {j : ℤ // -J < j} ↦ band ψ (2 * Real.pi * ξ) j) :=
    hξ.1.subtype _
  have hreal := congrArg ENNReal.ofReal hξ.2
  have hn' (j : {j : ℤ // -J < j}) : 0 ≤ band ψ (2 * Real.pi * ξ) j := hn j
  rw [hl, ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg hn')),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_tsum_of_nonneg hn' hs] at hreal
  simpa only [weight_eq, band, he, he', ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one] using hreal

private theorem energy_modulus (f ψ : ℝ → ℂ) (j : ℤ) :
    energy (modulusLayer ψ j f) = energy (cv f (dilate ψ j)) := by
  apply lintegral_congr
  intro x
  simp [modulusLayer, cv, ← ofReal_norm]

-- Integrating opposite frequencies gives the same value for a real input. This is
-- why it is the sum over positive rotations alone that appears in the layer identity.
private theorem one_layer_integrable {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2) (hr : ∀ x, (f x).im = 0) :
    energy (cv f (lowPass φ J)) +
      ∑' j : {j : ℤ // -J < j}, energy (modulusLayer ψ j f) = energy f := by
  let Λ := {j : ℤ // -J < j}
  let w (j : Λ) := weight (dilate ψ j)
  let v := weight (lowPass φ J)
  let F := weight f
  let b (j : Λ) (ξ : ℝ) := F ξ * w j ξ
  let c (j : Λ) (ξ : ℝ) := F ξ * w j (-ξ)
  obtain ⟨hψ, hφ⟩ := kernels_integrable hw
  have hiφ : Integrable (lowPass φ J) := dilate_integrable hφ (-J)
  have mF := weight_measurable hi
  have mw (j : Λ) : Measurable (w j) := weight_measurable (dilate_integrable hψ j)
  have mb (j : Λ) : Measurable (b j) := mF.mul (mw j)
  have mc (j : Λ) : Measurable (c j) := mF.mul ((mw j).comp measurable_neg)
  have me (j : Λ) : (∫⁻ ξ, c j ξ) = ∫⁻ ξ, b j ξ := by
    rw [← lintegral_neg_eq_self (b j)]
    apply lintegral_congr
    intro ξ
    simp only [c, b, F, weight_even hr]
  have hs (j : Λ) : (∫⁻ ξ, (2 : ℝ≥0∞)⁻¹ * (b j ξ + c j ξ)) = ∫⁻ ξ, b j ξ := by
    rw [lintegral_const_mul'' (2 : ℝ≥0∞)⁻¹ (f := fun ξ ↦ b j ξ + c j ξ)
      ((mb j).add (mc j)).aemeasurable,
      lintegral_add_left (f := b j) (mb j), me, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hp : ∀ᵐ ξ : ℝ, F ξ * v ξ + ∑' j : Λ, (2 : ℝ≥0∞)⁻¹ * (b j ξ + c j ξ) = F ξ := by
    filter_upwards [weight_partition hw J] with ξ h
    have he (j : Λ) : (2 : ℝ≥0∞)⁻¹ * (b j ξ + c j ξ) =
        F ξ * ((2 : ℝ≥0∞)⁻¹ * (w j ξ + w j (-ξ))) := by dsimp only [b, c]; ring
    simp only [he, ENNReal.tsum_mul_left, ← mul_add]
    change F ξ * (weight (lowPass φ J) ξ + _ ) = F ξ
    rw [h, mul_one]
  have he (j : Λ) : energy (modulusLayer ψ j f) = ∫⁻ ξ, b j ξ :=
    (energy_modulus _ _ _).trans (energy_cv hi hf (dilate_integrable hψ j))
  rw [energy_cv hi hf hiφ, ← energy_fourier hi hf]
  change (∫⁻ ξ, F ξ * v ξ) + (∑' j : Λ, energy (modulusLayer ψ j f)) = ∫⁻ ξ, F ξ
  simp_rw [he, ← hs]
  rw [← lintegral_tsum (f := fun (j : Λ) (ξ : ℝ) ↦ (2 : ℝ≥0∞)⁻¹ * (b j ξ + c j ξ))
      (fun j ↦ (measurable_const.mul ((mb j).add (mc j))).aemeasurable),
    ← lintegral_add_left (f := fun ξ ↦ F ξ * v ξ) (mF.mul (weight_measurable hiφ))]
  exact lintegral_congr_ae hp

private noncomputable def absSignal (f : ℝ → ℂ) (x : ℝ) : ℂ := ‖f x‖

private theorem abs_memLp {f : ℝ → ℂ} (hf : MemLp f 2) : MemLp (absSignal f) 2 := by
  apply hf.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable
    hf.norm.aestronglyMeasurable)
  exact .of_forall fun x ↦ by simp

private noncomputable def modulate (a : ℝ) (k : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.fourierChar (a * x) : ℂ) * k x

private theorem modulate_integrable {k : ℝ → ℂ} (hk : Integrable k) (a : ℝ) :
    Integrable (modulate a k) := by
  have hcont : Continuous fun x : ℝ ↦ (Real.fourierChar (a * x) : ℂ) :=
    continuous_subtype_val.comp <| Real.continuous_fourierChar.comp
      (continuous_const.mul continuous_id)
  apply hk.mono (hcont.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  exact .of_forall fun x ↦ by simp

private theorem weight_modulate (a : ℝ) (k : ℝ → ℂ) (ξ : ℝ) :
    weight (modulate a k) ξ = weight k (ξ - a) := by
  have h : 𝓕 (modulate a k) ξ = 𝓕 k (ξ - a) := by
    simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul, modulate]
    congr 1
    ext x
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      show -(x * ξ) + a * x = -(x * (ξ - a)) by ring]
  simp only [weight, h]

-- Fourier form of the modulus comparison: a nonnegative test kernel can be demodulated
-- before applying the modulus. The input need not be real.
private theorem modulus_frequency_comparison {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2)
    {r : ℝ → ℝ} (hr : Integrable r) (hn : ∀ x, 0 ≤ r x) (a : ℝ) :
    (∫⁻ ξ, weight f ξ * weight (fun x ↦ (r x : ℂ)) (ξ - a)) ≤
      ∫⁻ ξ, weight (absSignal f) ξ * weight (fun x ↦ (r x : ℂ)) ξ := by
  let k := fun x ↦ (r x : ℂ)
  have hk : Integrable k := hr.ofReal
  have hcmp (x : ℝ) : ‖cv f (modulate a k) x‖ ≤ ‖cv (absSignal f) k x‖ := by
    refine (norm_modulated_convolution_le f r (fun y ↦ (Real.fourierChar (a * y) : ℂ))
      hn (fun _ ↦ Circle.norm_coe _) x).trans ?_
    change _ ≤ ‖∫ y, (‖f y‖ : ℂ) * (r (x - y) : ℂ)‖
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.norm_real]
    exact Real.le_norm_self _
  change (∫⁻ ξ, weight f ξ * weight k (ξ - a)) ≤ ∫⁻ ξ, weight (absSignal f) ξ * weight k ξ
  have hm (ξ : ℝ) : weight k (ξ - a) = weight (modulate a k) ξ := (weight_modulate a k ξ).symm
  simp_rw [hm]
  have habs : Integrable (absSignal f) := hi.norm.ofReal
  rw [← energy_cv hi hf (modulate_integrable hk a), ← energy_cv habs (abs_memLp hf) hk]
  apply lintegral_mono
  intro x
  apply pow_le_pow_left₀ zero_le
  simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hcmp x)

private structure RealSignal where
  val : ℝ → ℂ
  property : Integrable val ∧ MemLp val 2 ∧ ∀ x, (val x).im = 0

private noncomputable def child {ψ : ℝ → ℂ} (hψ : Integrable ψ) (j : ℤ) (f : RealSignal) :
    RealSignal :=
  ⟨modulusLayer ψ j f.val,
    (f.property.1.integrable_convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (dilate_integrable hψ j)).norm.ofReal,
    abs_memLp (conv_memLp f.property.2.1 (dilate_integrable hψ j)), fun _ ↦ rfl⟩

private theorem path_child {ψ : ℝ → ℂ} (hψ : Integrable ψ) (J : ℤ) {m : ℕ}
    (p : Fin m → {j : ℤ // -J < j}) (f : RealSignal) :
    (propagator (fun j : {j : ℤ // -J < j} ↦ child hψ j) p f).val =
      propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f.val := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => exact ih (Fin.tail p) (child hψ (p 0) f)

private theorem finite_depth {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2) (hr : ∀ x, (f x).im = 0) (m : ℕ) :
    ∑ n ∈ Finset.range m, ∑' p : Fin n → {j : ℤ // -J < j},
        energy (windowedScattering ψ φ J p f) +
      ∑' p : Fin m → {j : ℤ // -J < j},
        energy (propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f) = energy f := by
  have hψ := (kernels_integrable hw).1
  have ident := cascade_eq (fun g : RealSignal ↦ energy (cv g.val (lowPass φ J)))
    (fun g : RealSignal ↦ energy g.val) (fun j : {j : ℤ // -J < j} ↦ child hψ j)
    (fun g ↦ one_layer_integrable hw J g.property.1 g.property.2.1 g.property.2.2)
    m ⟨f, hi, hf, hr⟩
  simpa only [path_child, windowedScattering, cv] using ident

-- Admissibility supplies a real, nonnegative comparison kernel at the boundary scale
-- `1 - J`: its Fourier energy is one at the origin and dominated by the window.
private theorem comparison_kernel {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ) :
    ∃ r : ℝ → ℝ, Integrable r ∧ (∀ x, 0 ≤ r x) ∧ weight (fun x ↦ (r x : ℂ)) 0 = 1 ∧
      ∀ ξ, weight (fun x ↦ (r x : ℂ)) ξ ≤ weight (lowPass φ J) ξ := by
  obtain ⟨_, _, ρ, hn, hi, hd, hz, _⟩ := ha
  let s := 1 - J
  let r := fun x ↦ (2 : ℝ) ^ s * ρ (2 ^ s * x)
  have heq : (fun x ↦ (r x : ℂ)) = dilate (fun x ↦ (ρ x : ℂ)) s := by
    funext x
    simp [dilate, r]
  have hzero : 𝓕 (fun x ↦ (ρ x : ℂ)) 0 = 1 := by simpa [angularFourier] using hz
  refine ⟨r, (hi.comp_mul_left' (by positivity : (2 : ℝ) ^ s ≠ 0)).const_mul _,
    fun x ↦ mul_nonneg (by positivity) (hn _), ?_, fun ξ ↦ ?_⟩
  · simp [heq, weight, fourier_dilate, hzero]
  · have hscale : (2 : ℝ) * 2 ^ (-s) = 2 ^ J := by
      have e : (1 : ℤ) + -s = J := by dsimp [s]; omega
      simpa only [zpow_one, e] using (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (1 : ℤ) (-s)).symm
    let u := (2 : ℝ) ^ (-s) * ξ * (2 * Real.pi)
    have h₁ : u / (2 * Real.pi) = (2 : ℝ) ^ (-s) * ξ := by dsimp [u]; field_simp
    have h₂ : (2 * u) / (2 * Real.pi) = (2 : ℝ) ^ J * ξ := by
      rw [mul_div_assoc, h₁, ← mul_assoc, hscale]
    have h := hd u
    simp only [angularFourier, h₁, h₂] at h
    change weight (fun x ↦ (r x : ℂ)) ξ ≤ weight (dilate φ (-J)) ξ
    rw [heq, weight_eq, weight_eq, fourier_dilate, fourier_dilate, neg_neg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)

-- The translates of one normalized Fourier window cover each compact set. Unlike
-- an estimate for the whole line, the covering number is allowed to depend on the set.
private theorem compact_frequency_control {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ)
    {K : Set ℝ} (hK : IsCompact K) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : ℝ → ℂ},
      Integrable f → MemLp f 2 → absSignal f = f →
      (∫⁻ ξ in K, weight f ξ) ≤ C * energy (cv f (lowPass φ J)) := by
  classical
  obtain ⟨r, hi, hn, hz, hle⟩ := comparison_kernel ha J
  let k := fun x ↦ (r x : ℂ)
  have hk : Integrable k := hi.ofReal
  have hc : Continuous (𝓕 k) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hk
  have hcw : Continuous (weight k) := by
    simp_rw [show weight k = fun ξ ↦ ENNReal.ofReal (‖𝓕 k ξ‖ ^ 2) from funext (weight_eq k)]
    exact ENNReal.continuous_ofReal.comp (hc.norm.pow 2)
  let V (a : ℝ) := {ξ : ℝ | (2 : ℝ≥0∞)⁻¹ < weight k (ξ - a)}
  have ho (a : ℝ) : IsOpen (V a) :=
    isOpen_lt continuous_const (hcw.comp (continuous_id.sub continuous_const))
  have hmem (a : ℝ) : a ∈ V a := by
    change (2 : ℝ≥0∞)⁻¹ < weight k (a - a)
    rw [sub_self, hz]
    exact ENNReal.inv_lt_one.mpr (by norm_num)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V ho (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, hmem a⟩)
  refine ⟨2 * t.card, by finiteness, ?_⟩
  intro f hf h₂ hfabs
  have htest (a : ℝ) : (∫⁻ ξ, weight f ξ * weight k (ξ - a)) ≤ energy (cv f (lowPass φ J)) := by
    have hc' := modulus_frequency_comparison hf h₂ hi hn a
    rw [hfabs] at hc'
    have hlp : Integrable (lowPass φ J) := dilate_integrable (kernels_integrable ha.1).2 (-J)
    rw [energy_cv hf h₂ hlp]
    exact hc'.trans (lintegral_mono fun ξ ↦ mul_le_mul_of_nonneg_left (hle ξ) zero_le)
  let B (a ξ : ℝ) := weight f ξ * weight k (ξ - a)
  have hm (a : ℝ) : Measurable (B a) := (weight_measurable hf).mul
    ((weight_measurable hk).comp (measurable_id.sub_const a))
  have hpt (ξ : ℝ) (hξ : ξ ∈ K) : weight f ξ ≤ 2 * ∑ a ∈ t, B a ξ := by
    obtain ⟨a, ha', haξ⟩ := Set.mem_iUnion₂.mp (ht hξ)
    have hA : (2 : ℝ≥0∞)⁻¹ ≤ weight k (ξ - a) := le_of_lt haξ
    have hb := mul_le_mul_of_nonneg_left hA (zero_le : 0 ≤ weight f ξ)
    calc weight f ξ = 2 * (weight f ξ * (2 : ℝ≥0∞)⁻¹) := by
            rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 2 * B a ξ := mul_le_mul_of_nonneg_left hb zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ (zero_le : 0 ≤ B i ξ)) ha') zero_le
  calc
    (∫⁻ ξ in K, weight f ξ) ≤ ∫⁻ ξ in K, 2 * ∑ a ∈ t, B a ξ :=
      lintegral_mono_ae ((ae_restrict_mem hK.measurableSet).mono hpt)
    _ ≤ ∫⁻ ξ, 2 * ∑ a ∈ t, B a ξ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 2 * ∑ a ∈ t, ∫⁻ ξ, B a ξ := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum t fun a _ ↦ hm a]
    _ ≤ 2 * ∑ _a ∈ t, energy (cv f (lowPass φ J)) := by
      gcongr with a _
      exact htest a
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private theorem output_depth_tendsto {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2) (hr : ∀ x, (f x).im = 0) :
    Tendsto (fun m ↦ ∑' p : Fin m → {j : ℤ // -J < j}, energy (windowedScattering ψ φ J p f))
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
  apply ne_top_of_le_ne_top (b := energy f)
  · rw [energy_as_norm hf]; finiteness
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun m ↦ le_self_add.trans (finite_depth hw J hi hf hr m).le

private theorem path_abs {ψ : ℝ → ℂ} {J : ℤ} (m : ℕ)
    (p : Fin (m + 1) → {j : ℤ // -J < j}) (f : ℝ → ℂ) :
    absSignal (propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f) =
      propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f := by
  induction m generalizing f with
  | zero => funext x; simp [propagator, absSignal, modulusLayer]
  | succ m ih => exact ih (Fin.tail p) (modulusLayer ψ (p 0) f)

private theorem compact_depth_decay {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ)
    {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2) (hr : ∀ x, (f x).im = 0)
    {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun m ↦ ∑' p : Fin m → {j : ℤ // -J < j}, ∫⁻ ξ in K,
      weight (propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f) ξ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := compact_frequency_control ha J hK
  have h := ENNReal.Tendsto.const_mul (a := C) (output_depth_tendsto ha.1 J hi hf hr) (Or.inr hC)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro p
  let g : RealSignal := ⟨f, hi, hf, hr⟩
  have hψ := (kernels_integrable ha.1).1
  let hpath := propagator (fun j : {j : ℤ // -J < j} ↦ child hψ j) p g
  have he := path_child hψ J p g
  have hp := hpath.property
  change Integrable (propagator _ p g).val ∧ _ at hp
  rw [he] at hp
  exact hc hp.1 hp.2.1 (path_abs m p f)

private theorem conv_sub_ae {f g k : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hk : Integrable k) : cv (f - g) k =ᵐ[volume] cv f k - cv g k := by
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  filter_upwards [(hf.convolution_integrand L hk).prod_right_ae,
    (hg.convolution_integrand L hk).prod_right_ae] with x h₁ h₂
  change (∫ y, (f y - g y) * k (x - y)) = (∫ y, f y * k (x - y)) - ∫ y, g y * k (x - y)
  simp_rw [sub_mul]
  exact integral_sub h₁ h₂

private theorem energy_congr {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) : energy f = energy g := by
  apply lintegral_congr_ae
  filter_upwards [he] with x hx using congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) hx

private theorem child_distance {ψ : ℝ → ℂ} (hψ : Integrable ψ) (j : ℤ) (f g : RealSignal) :
    energy ((child hψ j f).val - (child hψ j g).val) ≤
      energy (cv (f.val - g.val) (dilate ψ j)) := by
  apply lintegral_mono_ae
  filter_upwards [conv_sub_ae f.property.1 g.property.1 (dilate_integrable hψ j)] with x hx
  apply pow_le_pow_left₀ zero_le
  rw [hx]
  simp only [Pi.sub_apply, child, modulusLayer, ← ofReal_norm, ← Complex.ofReal_sub,
    Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le _ _)

private noncomputable abbrev H := Lp ℂ 2 (volume : Measure ℝ)

private noncomputable def input (f : RealSignal) : H := f.property.2.1.toLp f.val

private noncomputable instance : PseudoMetricSpace RealSignal :=
  PseudoMetricSpace.induced input inferInstance

private theorem dist_energy {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    edist (hf.toLp f) (hg.toLp g) ^ 2 = energy (f - g) := by
  rw [Lp.edist_toLp_toLp, energy_as_norm (hf.sub hg), Lp.eNorm_toLp]

private noncomputable def average {k : ℝ → ℂ} (hk : Integrable k) (f : RealSignal) : H :=
  (conv_memLp f.property.2.1 hk).toLp _

private theorem layer_bound {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (f g : RealSignal) :
    edist (average (k := lowPass φ J) (dilate_integrable (kernels_integrable hw).2 (-J)) f)
        (average (k := lowPass φ J) (dilate_integrable (kernels_integrable hw).2 (-J)) g) ^ 2 +
      ∑' j : {j : ℤ // -J < j}, edist (child (kernels_integrable hw).1 j f)
        (child (kernels_integrable hw).1 j g) ^ 2 ≤ edist f g ^ 2 := by
  let k := lowPass φ J
  have hk : Integrable k := dilate_integrable (kernels_integrable hw).2 (-J)
  have hψ := (kernels_integrable hw).1
  have hrow := one_layer_integrable hw J (f.property.1.sub g.property.1)
    (f.property.2.1.sub g.property.2.1) (fun x ↦ by simp [f.property.2.2, g.property.2.2])
  simp_rw [energy_modulus] at hrow
  have hd (a b : RealSignal) : edist a b ^ 2 = energy (a.val - b.val) :=
    dist_energy a.property.2.1 b.property.2.1
  have hav : edist (average hk f) (average hk g) ^ 2 = energy (cv (f.val - g.val) k) :=
    (dist_energy (conv_memLp f.property.2.1 hk) (conv_memLp g.property.2.1 hk)).trans
      (energy_congr (conv_sub_ae f.property.1 g.property.1 hk)).symm
  change edist (average hk f) (average hk g) ^ 2 + _ ≤ _
  simp_rw [hav, hd]
  exact (add_le_add le_rfl (tsum_le_tsum (fun (j : {j : ℤ // -J < j}) ↦
    child_distance hψ j f g))).trans hrow.le

-- The same one-layer estimate bounds distances at the frontier and at all the outputs.
private theorem depth_distance {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (f g : RealSignal) (m : ℕ) :
    ∑' p : Fin m → {j : ℤ // -J < j}, energy
      (propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f.val -
        propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p g.val) ≤
      energy (f.val - g.val) := by
  have h := le_add_self.trans (sum_edist_sq_le _ _ (layer_bound hw J) m f g)
  have hd (a b : RealSignal) : edist a b ^ 2 = energy (a.val - b.val) :=
    dist_energy a.property.2.1 b.property.2.1
  simpa only [hd, path_child] using h

private noncomputable def translate (t : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x ↦ f (x + t)

private theorem cv_translate (t : ℝ) (f k : ℝ → ℂ) :
    cv (translate t f) k = translate t (cv f k) := by
  funext x
  change (∫ y, f (y + t) * k (x - y)) = ∫ y, f y * k (x + t - y)
  simpa only [add_sub_add_right_eq_sub] using
    integral_add_right_eq_self (fun y ↦ f y * k (x + t - y)) t

private theorem propagate_translate (t : ℝ) (ψ : ℝ → ℂ) (J : ℤ) {m : ℕ}
    (p : Fin m → {j : ℤ // -J < j}) (f : ℝ → ℂ) :
    propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p (translate t f) =
      translate t (propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f) := by
  have hstep (i : ℤ) (g : ℝ → ℂ) : modulusLayer ψ i (translate t g) =
      translate t (modulusLayer ψ i g) := congrArg absSignal (cv_translate t g (dilate ψ i))
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change propagator _ (Fin.tail p) (modulusLayer ψ (p 0) (translate t f)) = _
    rw [hstep]
    exact ih _ _

private theorem depth_translation_bound {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (f : RealSignal) (t : ℝ) (m : ℕ) :
    (∑' p : Fin m → {j : ℤ // -J < j},
      let h := propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f.val
      energy (translate t h - h)) ≤ energy (translate t f.val - f.val) := by
  let g : RealSignal := ⟨translate t f.val, f.property.1.comp_add_right t,
    f.property.2.1.comp_measurePreserving (measurePreserving_add_right volume t),
    fun x ↦ f.property.2.2 (x + t)⟩
  have h := depth_distance hw J g f m
  change (∑' p : Fin m → {j : ℤ // -J < j},
    energy (propagator _ p (translate t f.val) - propagator _ p f.val)) ≤ _ at h
  simpa only [propagate_translate] using h

private theorem translation_energy {f : ℝ → ℂ} (hi : Integrable f) (h₂ : MemLp f 2) (t : ℝ) :
    energy (translate t f - f) =
      ∫⁻ ξ, ‖(Real.fourierChar (t * ξ) : ℂ) - 1‖ₑ ^ 2 * weight f ξ := by
  have ht : Integrable (translate t f) := hi.comp_add_right t
  have ht₂ : MemLp (translate t f) 2 :=
    h₂.comp_measurePreserving (measurePreserving_add_right volume t)
  rw [← energy_fourier (ht.sub hi) (ht₂.sub h₂)]
  apply lintegral_congr
  intro ξ
  have hsub : 𝓕 (translate t f - f) ξ = 𝓕 (translate t f) ξ - 𝓕 f ξ := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 ht)
      ((Real.fourierIntegral_convergent_iff ξ).2 hi)
  have hshift : 𝓕 (translate t f) ξ = (Real.fourierChar (t * ξ) : ℂ) * 𝓕 f ξ := by
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) f t) ξ
    change 𝓕 (translate t f) ξ = Real.fourierChar ((innerₗ ℝ) t ξ) • 𝓕 f ξ at h
    simpa [Circle.smul_def, Real.inner_apply, mul_comm] using h
  simp [weight, hsub, hshift, ← sub_one_mul, mul_pow]

private noncomputable def phaseDiff (t ξ : ℝ) : ℝ≥0∞ :=
  ‖(Real.fourierChar (t * ξ) : ℂ) - 1‖ₑ ^ 2

private theorem phase_meas (d : ℝ) : Measurable fun z : ℝ × ℝ ↦ phaseDiff (d * z.1) z.2 := by
  have hc : Continuous (fun z : ℝ × ℝ ↦ (Real.fourierChar (d * z.1 * z.2) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_const.mul continuous_fst).mul continuous_snd))
  exact (hc.sub continuous_const).measurable.eNorm.pow_const 2

-- The time variable is normalized to the unit interval. Its averaged multiplier is
-- 2(1 - sin(a)/a), with a = 2πdξ. It majorizes one away from a compact interval.
private theorem phase_average {d ξ : ℝ} (hd : 0 < d) (hξ : 1 / d ≤ |ξ|) :
    1 ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, phaseDiff (d * s) ξ := by
  let a := 2 * Real.pi * d * ξ
  have hab : 2 ≤ |a| := by
    have h := (div_le_iff₀ hd).mp hξ
    simp only [a, abs_mul, abs_of_pos hd, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le, Real.two_le_pi]
  have ha : a ≠ 0 := by intro e; norm_num [e] at hab
  let F (s : ℝ) := 2 * (1 - Real.cos (s * a))
  have hF (s : ℝ) : 0 ≤ F s := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have he (s : ℝ) : phaseDiff (d * s) ξ = ENNReal.ofReal (F s) := by
    rw [phaseDiff, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    let z : ℂ := Real.fourierChar (d * s * ξ)
    have hz : ‖z‖ = 1 := Circle.norm_coe _
    have hnorm := Complex.sq_norm z
    have hzre : z.re = Real.cos (s * a) := by
      simp only [z, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re]
      congr 1; dsimp [a]; ring
    change ‖z - 1‖ ^ 2 = _
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    simp only [hz, one_pow, Complex.normSq_apply] at hnorm
    dsimp [F]; rw [← hzre]; nlinarith
  simp_rw [he]
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hcalc : (∫ s in (0 : ℝ)..1, F s) = 2 * (1 - Real.sin a / a) := by
    have hder (s : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * (t - Real.sin (t * a) / a)) (F s) s := by
      have h := (((hasDerivAt_id s).mul_const a).sin.div_const a)
      convert (((hasDerivAt_id s).sub h).const_mul 2) using 1 <;> dsimp [F]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
      (hc.intervalIntegrable _ _)]
    simp
  have hratio : Real.sin a / a ≤ 1 / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_div, div_le_div_iff₀ (abs_pos.mpr ha) (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_le.mpr (And.intro (Real.neg_one_le_sin a) (Real.sin_le_one a))]
  have hint : 1 ≤ ∫ s in Set.Ioc (0 : ℝ) 1, F s := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hcalc]; linarith
  simpa only [ENNReal.ofReal_one, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (.of_forall hF)] using
    ENNReal.ofReal_le_ofReal hint

private theorem translation_small {f : ℝ → ℂ} (hf : MemLp f 2) :
    Tendsto (fun t ↦ energy (translate t f - f)) (𝓝 0) (𝓝 0) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let F := hf.toLp f
  have hc : Continuous (fun t : ℝ ↦ DomAddAct.mk t +ᵥ F) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have he (t : ℝ) : energy (translate t f - f) = edist (DomAddAct.mk t +ᵥ F) F ^ 2 := by
    have ht : MemLp (translate t f) 2 :=
      hf.comp_measurePreserving (measurePreserving_add_right volume t)
    rw [energy_as_norm (ht.sub hf), Lp.eNorm_toLp]
    dsimp [F]; rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    change eLpNorm ((fun x ↦ f (x + t)) - f) 2 volume ^ 2 =
      eLpNorm ((fun x ↦ f (t + x)) - f) 2 volume ^ 2
    simp only [add_comm t]
  simp_rw [he]
  simpa using ENNReal.Tendsto.pow (n := 2)
    ((hc.edist (continuous_const : Continuous fun _ : ℝ ↦ F)).tendsto 0)

private theorem path_regular {ψ : ℝ → ℂ} (hψ : Integrable ψ) (J : ℤ) {m : ℕ}
    (p : Fin m → {j : ℤ // -J < j}) (f : RealSignal) :
    let g := propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f.val
    Integrable g ∧ MemLp g 2 := by
  let g := propagator (fun j : {j : ℤ // -J < j} ↦ child hψ j) p f
  have h : Integrable g.val ∧ MemLp g.val 2 := ⟨g.property.1, g.property.2.1⟩
  simpa only [g, path_child] using h

private theorem uniform_tail {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (f : RealSignal) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : Set ℝ, IsCompact K ∧ ∀ m,
      (∑' p : Fin m → {j : ℤ // -J < j}, ∫⁻ ξ in Kᶜ,
        weight (propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p f.val) ξ) ≤ ε := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    ((translation_small f.property.2.1).eventually (gt_mem_nhds hε))
  let d := r / 2
  have hd : 0 < d := half_pos hr
  let K := Set.Icc (-(1 / d)) (1 / d)
  refine ⟨K, isCompact_Icc, fun m ↦ ?_⟩
  let Λ := {j : ℤ // -J < j}
  let g (p : Fin m → Λ) := propagator (fun j : Λ ↦ modulusLayer ψ j) p f.val
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hp (p : Fin m → Λ) := path_regular (kernels_integrable hw).1 J p f
  let B (p : Fin m → Λ) (s ξ : ℝ) := phaseDiff (d * s) ξ * weight (g p) ξ
  have hm (p : Fin m → Λ) : Measurable (Function.uncurry (B p)) :=
    (phase_meas d).mul ((weight_measurable (hp p).1).comp measurable_snd)
  have hswap (p : Fin m → Λ) : (∫⁻ ξ in Kᶜ, weight (g p) ξ) ≤ ∫⁻ s, ∫⁻ ξ, B p s ξ ∂volume ∂μ := by
    rw [lintegral_lintegral_swap (hm p).aemeasurable]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl : MeasurableSet Kᶜ)] with ξ hξ
    have hout : 1 / d ≤ |ξ| := by
      by_contra! hn
      exact hξ (abs_lt.mp hn |>.imp le_of_lt le_of_lt)
    change weight (g p) ξ ≤ ∫⁻ s, phaseDiff (d * s) ξ * weight (g p) ξ ∂μ
    rw [lintegral_mul_const' _ _ (by unfold weight; finiteness)]
    exact le_mul_of_one_le_left' (phase_average hd hout)
  calc
    _ ≤ ∑' p, ∫⁻ s, ∫⁻ ξ, B p s ξ ∂volume ∂μ := tsum_le_tsum hswap
    _ = ∫⁻ s, ∑' p, ∫⁻ ξ, B p s ξ ∂volume ∂μ :=
      (lintegral_tsum (fun p ↦ (hm p).lintegral_prod_right'.aemeasurable)).symm
    _ ≤ ∫⁻ _ : ℝ, ε ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with s hs
      have he (p : Fin m → Λ) : (∫⁻ ξ, B p s ξ) = energy (translate (d * s) (g p) - g p) :=
        (translation_energy (hp p).1 (hp p).2 _).symm
      simp_rw [he]
      apply (depth_translation_bound hw J f (d * s) m).trans
      apply le_of_lt (hb ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hd.le hs.1.le)]
      exact (mul_le_of_le_one_right hd.le hs.2).trans_lt (half_lt_self hr)
    _ = ε := by simp [μ, Real.volume_Ioc]

private theorem integrable_identity {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ)
    (f : RealSignal) : ∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
      energy (windowedScattering ψ φ J p.2 f.val) = energy f.val := by
  let Λ := {j : ℤ // -J < j}
  let g {m} (p : Fin m → Λ) := propagator (fun j : Λ ↦ modulusLayer ψ j) p f.val
  let R (m : ℕ) := ∑' p : Fin m → Λ, energy (g p)
  have hR : Tendsto R atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun b hb ↦ (not_lt_of_ge zero_le hb).elim, fun b hb ↦ ?_⟩
    obtain ⟨e, he, heb⟩ := exists_between hb
    obtain ⟨K, hK, htail⟩ := uniform_tail ha.1 J f he
    let L (m : ℕ) := ∑' p : Fin m → Λ, ∫⁻ ξ in K, weight (g p) ξ
    have hL : Tendsto L atTop (𝓝 0) := compact_depth_decay ha J f.property.1 f.property.2.1
      f.property.2.2 hK
    have hlim : Tendsto (fun m ↦ L m + e) atTop (𝓝 e) := by
      simpa using hL.add (tendsto_const_nhds (x := e))
    filter_upwards [hlim.eventually (gt_mem_nhds heb)] with m hm
    refine lt_of_le_of_lt ?_ hm
    have heq (p : Fin m → Λ) : energy (g p) = (∫⁻ ξ in K, weight (g p) ξ) +
        ∫⁻ ξ in Kᶜ, weight (g p) ξ := by
      obtain ⟨hi, h₂⟩ := path_regular (kernels_integrable ha.1).1 J p f
      rw [lintegral_add_compl _ hK.measurableSet, energy_fourier hi h₂]
    simpa only [R, heq, tsum_add, L] using
      (add_le_add (le_refl (L m)) (htail m))
  let S (m : ℕ) := ∑' p : Fin m → Λ, energy (windowedScattering ψ φ J p f.val)
  have hS := (CompleteLattice.summable (f := S)).hasSum.tendsto_sum_nat
  have h := hS.add hR
  have hid (m : ℕ) : (∑ n ∈ Finset.range m, S n) + R m = energy f.val :=
    finite_depth ha.1 J f.property.1 f.property.2.1 f.property.2.2 m
  simp only [hid, add_zero] at h
  rw [tsum_sigma']
  exact tendsto_nhds_unique h tendsto_const_nhds

private abbrev paths (J : ℤ) := Σ m, Fin m → {j : ℤ // -J < j}

private noncomputable def coeff {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (f : RealSignal) (p : paths J) : H :=
  average (k := lowPass φ J) (dilate_integrable (kernels_integrable hw).2 (-J))
    (propagator (fun j : {j : ℤ // -J < j} ↦ child (kernels_integrable hw).1 j) p.2 f)

private theorem coeff_energy {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (f : RealSignal) (p : paths J) : ‖coeff hw J f p‖ₑ ^ 2 =
      energy (windowedScattering ψ φ J p.2 f.val) := by
  unfold coeff average
  rw [← energy_as_norm, path_child]; rfl

private theorem lp_energy {ι : Type*} (u : lp (fun _ : ι ↦ H) 2) :
    ‖u‖ₑ ^ 2 = ∑' i, ‖u i‖ₑ ^ 2 := by
  have hs : Summable (fun i ↦ ‖u i‖ ^ 2) := by simpa using (lp.memℓp u).summable (by norm_num)
  have h : ‖u‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs] using congrArg ENNReal.ofReal h

private noncomputable def output {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ)
    (f : RealSignal) : lp (fun _ : paths J ↦ H) 2 := by
  refine ⟨coeff ha.1 J f, memℓp_gen ?_⟩
  have h : (∑' p, ‖coeff ha.1 J f p‖ₑ ^ 2) ≠ ∞ := by
    simp_rw [coeff_energy]; rw [integrable_identity ha, energy_as_norm f.property.2.1]; finiteness
  simpa using ENNReal.summable_toReal h

private theorem output_energy {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ)
    (f : RealSignal) : ‖output ha J f‖ₑ ^ 2 = ‖input f‖ₑ ^ 2 := by
  rw [lp_energy]
  change (∑' p, ‖coeff ha.1 J f p‖ₑ ^ 2) = _
  simp_rw [coeff_energy]; rw [integrable_identity ha, energy_as_norm f.property.2.1]; rfl

private theorem output_lipschitz {ψ φ : ℝ → ℂ} (ha : IsAdmissible ψ φ) (J : ℤ) :
    LipschitzWith 1 (output ha J) := by
  intro f g
  rw [ENNReal.coe_one, one_mul, ← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.rpow_two, ENNReal.rpow_two, eDist_eq_eNorm_sub, lp_energy]
  change (∑' p, ‖coeff ha.1 J f p - coeff ha.1 J g p‖ₑ ^ 2) ≤ _
  have hd := tsum_edist_sq_le _ _ (layer_bound ha.1 J) f g
  change (∑' p : paths J, edist (coeff ha.1 J f p) (coeff ha.1 J g p) ^ 2) ≤ _ at hd
  simpa only [eDist_eq_eNorm_sub] using hd

private theorem approx_input {f : ℝ → ℂ} (hf : MemLp f 2) (hr : ∀ x, (f x).im = 0) :
    ∃ u : ℕ → RealSignal, Tendsto (fun n ↦ input (u n)) atTop (𝓝 (hf.toLp f)) := by
  classical
  let K (n : ℕ) := Set.Icc (-(n : ℝ)) (n : ℝ)
  let g (n : ℕ) := (K n).indicator f
  have hm (n : ℕ) : MemLp (g n) 2 := hf.indicator measurableSet_Icc.nullMeasurableSet
  let u (n : ℕ) : RealSignal := ⟨g n, ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ)))).integrable_indicator measurableSet_Icc,
    hm n, fun x ↦ by by_cases hx : x ∈ K n <;> simp [g, hx, hr]⟩
  refine ⟨u, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hm f hf).mpr ?_⟩
  have hlim : Tendsto (fun n ↦ energy (g n - f)) atTop (𝓝 0) := by
    have he : energy f ≠ ∞ := by rw [energy_as_norm hf]; finiteness
    have h := tendsto_lintegral_of_dominated_convergence' (f := fun _ : ℝ ↦ 0)
      (fun x ↦ ‖f x‖ₑ ^ 2) (fun n ↦ ((hm n).sub hf).aestronglyMeasurable.eNorm.pow_const 2)
      (fun n ↦ .of_forall fun x ↦ by by_cases hx : x ∈ K n <;> simp [g, Set.indicator, hx])
      he (ae_of_all _ fun x ↦ ?_)
    · simpa only [energy, lintegral_zero] using h
    · obtain ⟨N, hN⟩ := exists_nat_ge |x|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ K n := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
      simp [g, Set.indicator, hx]
  have he (n : ℕ) : energy (g n - f) = eLpNorm (g n - f) 2 volume ^ 2 := by
    rw [energy_as_norm ((hm n).sub hf), Lp.eNorm_toLp]
  have hroot (x : ℝ≥0∞) : (x ^ 2) ^ (2 : ℝ)⁻¹ = x := by
    simpa using ENNReal.pow_rpow_inv_natCast (by decide : 2 ≠ 0) x
  simpa only [he, hroot,
    ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)] using hlim.ennrpow_const (2 : ℝ)⁻¹

-- Each coordinate is continuous on the whole input space, not just on the dense
-- integrable subclass. This identifies the coordinates of the Hilbert-space limit.
private theorem dilate_sq_integrable {k : ℝ → ℂ} (hk : Integrable k) {C : ℝ}
    (hC : ∀ x, ‖k x‖ ≤ C) (j : ℤ) : MemLp (dilate k j) 2 := by
  have h := dilate_integrable hk j
  apply (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
  let B := ‖(2 : ℂ) ^ j‖ * C
  have hb (x : ℝ) : ‖dilate k j x‖ ≤ B := by
    rw [dilate, norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  apply (h.norm.mul_const B).mono' (h.aestronglyMeasurable.norm.pow 2)
  exact .of_forall fun x ↦ by simpa [sq, Real.norm_of_nonneg] using
    (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg (dilate k j x)))

private theorem kernels_sq_integrable {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (j : ℤ) :
    MemLp (dilate ψ j) 2 ∧ MemLp (dilate φ j) 2 := by
  obtain ⟨hψ, hφ⟩ := kernels_integrable hw
  obtain ⟨C, h⟩ := hw.2.2.2.2.1
  have hb (x : ℝ) : ‖ψ x‖ ≤ C ∧ ‖φ x‖ ≤ C := by
    have hx := h 0 (by decide) x
    simp only [iteratedDeriv_zero] at hx
    have hpos : 0 ≤ C := (mul_nonneg (norm_nonneg _) (by positivity)).trans
      ((le_div_iff₀ (by positivity)).mp hx.1)
    have hh : C / (1 + |x|) ^ 3 ≤ C :=
      div_le_self hpos (one_le_pow₀ (by linarith [abs_nonneg x]))
    exact ⟨hx.1.trans hh, hx.2.trans hh⟩
  exact ⟨dilate_sq_integrable hψ (fun x ↦ (hb x).1) j,
    dilate_sq_integrable hφ (fun x ↦ (hb x).2) j⟩

private theorem conv_limit {k : ℝ → ℂ} (hk : Integrable k) (hk₂ : MemLp k 2)
    {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (hu : ∀ n, MemLp (u n) 2) (hf : MemLp f 2)
    (h : Tendsto (fun n ↦ eLpNorm (u n - f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (cv (u n) k - cv f k) 2 volume) atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.mul_const (b := eLpNorm k 1 volume) h
    (Or.inr (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) ?_
  intro n
  have he : cv (u n) k - cv f k = cv (u n - f) k := by
    funext x
    change (∫ y, u n y * k (x - y)) - (∫ y, f y * k (x - y)) = ∫ y, (u n y - f y) * k (x - y)
    simp_rw [sub_mul]
    let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
    exact (integral_sub (ConvolutionExists.of_memLp_memLp L (hu n) hk₂ x)
      (ConvolutionExists.of_memLp_memLp L hf hk₂ x)).symm
  change eLpNorm (cv (u n) k - cv f k) 2 volume ≤ _
  rw [he]; exact conv_bound ((hu n).sub hf) hk

private theorem abs_bound {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    eLpNorm (absSignal f - absSignal g) 2 volume ≤ eLpNorm (f - g) 2 volume := by
  apply eLpNorm_mono ((abs_memLp hf).sub (abs_memLp hg)).aestronglyMeasurable
  intro x
  simpa only [absSignal, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    using abs_norm_sub_norm_le (f x) (g x)

private theorem path_limit {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    {m : ℕ} (p : Fin m → {j : ℤ // -J < j}) {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hu : ∀ n, MemLp (u n) 2) (hf : MemLp f 2)
    (h : Tendsto (fun n ↦ eLpNorm (u n - f) 2 volume) atTop (𝓝 0)) :
    let P := propagator (fun j : {j : ℤ // -J < j} ↦ modulusLayer ψ j) p
    (∀ n, MemLp (P (u n)) 2) ∧ MemLp (P f) 2 ∧
      Tendsto (fun n ↦ eLpNorm (P (u n) - P f) 2 volume) atTop (𝓝 0) := by
  induction m generalizing f u with
  | zero => exact ⟨hu, hf, h⟩
  | succ m ih =>
    have hk := dilate_integrable (kernels_integrable hw).1 (p 0)
    have hcu (n) := conv_memLp (hu n) hk
    have hcf := conv_memLp hf hk
    apply ih (Fin.tail p) (fun n ↦ abs_memLp (hcu n)) (abs_memLp hcf)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (conv_limit hk (kernels_sq_integrable hw _).1 hu hf h) (fun _ ↦ zero_le)
      (fun n ↦ abs_bound (hcu n) hcf)

private theorem coeff_limit {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (u : ℕ → RealSignal) {f : ℝ → ℂ} (hf : MemLp f 2)
    (h : Tendsto (fun n ↦ input (u n)) atTop (𝓝 (hf.toLp f))) (p : paths J) :
    ∃ hS : MemLp (windowedScattering ψ φ J p.2 f) 2,
      Tendsto (fun n ↦ coeff hw J (u n) p) atTop (𝓝 (hS.toLp _)) := by
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ (u n).val)
    (fun n ↦ (u n).property.2.1) f hf).mp h
  obtain ⟨hPu, hPf, hP⟩ := path_limit hw J p.2 (fun n ↦ (u n).property.2.1) hf h'
  have hk : Integrable (lowPass φ J) := dilate_integrable (kernels_integrable hw).2 (-J)
  have hSu (n) := conv_memLp (hPu n) hk
  have hS := conv_memLp hPf hk
  refine ⟨hS, ?_⟩
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hSu _ hS).mpr
    (conv_limit hk (kernels_sq_integrable hw (-J)).2 hPu hPf hP)
  apply hlim.congr (fun n ↦ ?_)
  unfold coeff average
  apply MemLp.toLp_congr
  rw [path_child]

/-- **Energy conservation of the windowed scattering transform** (S. Mallat, *Group invariant
scattering*, Comm. Pure Appl. Math. 65 (2012), Theorem 2.6, equation (32), in dimension `d = 1`
for real-valued signals). If `ψ` is an admissible scattering wavelet with low-pass `φ`
(conditions (9), (29), (30)), then for every `J ∈ ℤ` and every real-valued `f ∈ L²(ℝ)`,
`∑_{p ∈ P_J} ‖S_J[p] f‖² = ‖f‖²`, where `P_J` is the set of all finite paths of frequency
indices `j > -J`. -/
theorem tsum_lintegral_windowedScattering_eq
    {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hreal : ∀ x, (f x).im = 0) :
    ∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
        ∫⁻ x, ‖windowedScattering ψ φ J p.2 f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  obtain ⟨u, hu⟩ := approx_input hf hreal
  have hc : CauchySeq u := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((output_lipschitz hψ J).uniformContinuous.comp_cauchySeq hc)
  have hnorm : ‖v‖ₑ ^ 2 = ‖hf.toLp f‖ₑ ^ 2 := by
    have h₁ := ENNReal.Tendsto.pow (n := 2) hv.eNorm
    have h₂ := ENNReal.Tendsto.pow (n := 2) hu.eNorm
    apply tendsto_nhds_unique h₁
    exact h₂.congr (fun n ↦ (output_energy hψ J (u n)).symm)
  have hcoord (p : paths J) : energy (windowedScattering ψ φ J p.2 f) = ‖v p‖ₑ ^ 2 := by
    obtain ⟨hS, hlim⟩ := coeff_limit hψ.1 J u hf hu p
    have he : v p = hS.toLp _ := tendsto_nhds_unique
      (((lp.lipschitzWith_one_eval 2 p).continuous.tendsto v).comp hv) hlim
    rw [energy_as_norm hS, he]
  change (∑' p : paths J, energy (windowedScattering ψ φ J p.2 f)) = energy f
  simpa only [hcoord, ← lp_energy, energy_as_norm hf] using hnorm

end MathlibExt.Analysis.Wavelet.ScatteringWanted
