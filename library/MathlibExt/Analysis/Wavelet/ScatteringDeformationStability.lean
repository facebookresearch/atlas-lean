/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.Wavelet.Scattering1D
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import MathlibExt.MeasureTheory.Integral.Lebesgue.SchurTest
import MathlibExt.MeasureTheory.Integral.YoungConvolution

/-!
# Deformation stability of one-dimensional scattering

For a fixed window scale and an admissible wavelet, the scattering transform of a real-valued
`L²(ℝ)` signal with finite mixed cascade norm is stable under bounded `C²` displacements with
bounded second derivative and first derivative of magnitude at most `1/2`.

## References

* [S. Mallat, *Group Invariant Scattering* (Theorem 2.12)][mallat2012groupinvariantscattering]
-/

namespace MathlibExt.Analysis.Wavelet.ScatteringWanted

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Wavelet.Scattering1D MathlibExt.Analysis.Wavelet.ScatteringCascade

private noncomputable def decay2 (v : ℝ) : ℝ := ((1 + |v|) ^ 2)⁻¹

private theorem int_decay2 : Integrable decay2 := by
  have he (x : ℝ) : (1 + ‖x‖) ^ (-(2 : ℝ)) = decay2 x := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.norm_eq_abs]; rfl
  simpa only [he] using (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by norm_num))

-- Low-pass smoothing, distortion of Lebesgue measure, and the bound for a single wavelet scale.
namespace DeformationEstimates

private noncomputable abbrev mult : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ

private theorem shift_envelope {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k) (r t T : ℝ) (ht : |t| ≤ T) :
    ‖k (r + t) - k r‖ₑ ≤ ∫⁻ u in Icc (-T) T, ‖deriv k (r + u)‖ₑ := by
  have hd (u : ℝ) : HasDerivAt (fun u => k (r + u)) (deriv k (r + u)) u := by
    simpa [Function.comp_def] using ((hk.differentiable one_ne_zero (r + u)).hasDerivAt.scomp u
      ((hasDerivAt_id u).const_add r))
  have hc : Continuous (fun u => deriv k (r + u)) :=
    hk.continuous_deriv le_rfl |>.comp (continuous_const.add continuous_id)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => hd u) (hc.intervalIntegrable 0 t)
  rw [add_zero] at he
  rw [← he, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set ?_)
  intro u hu
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  obtain ⟨hu₁, hu₂⟩ := hu
  exact ⟨le_trans (le_min (by linarith [abs_nonneg t]) hl) hu₁.le,
    hu₂.trans (max_le (le_trans (abs_nonneg t) ht) hr)⟩

private theorem integrable_of_decay {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C / (1 + |x|) ^ 3) : Integrable g := by
  have h := (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 3) (by norm_num)).const_mul C
  refine h.mono' hg.aestronglyMeasurable (.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |x|), div_eq_mul_inv] using hC x

private theorem scaled_kernel_regular {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) {C : ℝ}
    (h0 : ∀ x : ℝ, ‖φ x‖ ≤ C / (1 + |x|) ^ 3)
    (h1 : ∀ x : ℝ, ‖deriv φ x‖ ≤ C / (1 + |x|) ^ 3) (J : ℤ) :
    ContDiff ℝ 1 (lowPass φ J) ∧ MemLp (lowPass φ J) 2 volume ∧ Integrable (deriv (lowPass φ J)) :=
      by
  have hi := integrable_of_decay hφ.continuous h0
  have hdi := integrable_of_decay (hφ.continuous_deriv (by norm_num)) h1
  have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (by simpa using h0 0)
  have hb (x : ℝ) : ‖φ x‖ ≤ C := (h0 x).trans (div_le_self hC0 (one_le_pow₀ (by simp) ))
  have hi₂ : Integrable (fun x => ‖φ x‖ ^ 2) := by
    refine (hi.norm.const_mul C).mono' (by fun_prop) (.of_forall fun x => ?_)
    simpa [pow_two] using mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  let a : ℝ := 2 ^ (-J)
  have ha : a ≠ 0 := (zpow_pos two_pos _).ne'
  have hscale : (lowPass φ J) = fun x => (a : ℂ) * φ (a * x) := by
    funext x
    simp only [lowPass, a, Complex.ofReal_zpow, Complex.ofReal_ofNat]
  rw [hscale]
  have hc : ContDiff ℝ 1 (fun x => (a : ℂ) * φ (a * x)) := by
    exact contDiff_const.mul ((hφ.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))
  refine ⟨hc, (memLp_two_iff_integrable_sq_norm hc.continuous.aestronglyMeasurable).2 ?_, ?_⟩
  · simp only [norm_mul, mul_pow]
    exact (hi₂.comp_mul_left' ha).const_mul (‖(a : ℂ)‖ ^ 2)
  · have hd (x : ℝ) : deriv (fun x => (a : ℂ) * φ (a * x)) x =
          (a : ℂ) * (a • deriv φ (a * x)) := by
      exact (HasDerivAt.const_mul _ (((hφ.differentiable (by norm_num) (a * x)).hasDerivAt).scomp x
        (hasDerivAt_const_mul a))).deriv
    rw [show deriv (fun x => (a : ℂ) * φ (a * x)) = _ from funext hd]
    exact ((hdi.comp_mul_left' ha).smul a).const_mul _

private theorem lowPass_regular {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ) :
    ContDiff ℝ 1 (lowPass φ J) ∧ MemLp (lowPass φ J) 2 volume ∧ Integrable (deriv (lowPass φ J)) :=
      by
  obtain ⟨_, _, _, hφ, ⟨C, hC⟩, _⟩ := hw
  exact scaled_kernel_regular hφ (fun x => by simpa using (hC 0 (by decide) x).2)
    (fun x => by simpa using (hC 1 (by decide) x).2) J

private abbrev warp (τ : ℝ → ℝ) (x : ℝ) := x - τ x

private theorem warp_geometry {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
    (h₁ : ∀ x, |deriv τ x| ≤ 1 / 2) (h₀ : ∃ M, ∀ x, |τ x| ≤ M) :
    (∀ x, HasDerivAt (warp τ) (1 - deriv τ x) x) ∧ StrictMono (warp τ) ∧ Function.Surjective
      (warp τ) := by
  have hd (x : ℝ) : HasDerivAt (warp τ) (1 - deriv τ x) x :=
    (hasDerivAt_id x).sub ((hτ.differentiable (by norm_num) x).hasDerivAt)
  refine ⟨hd, strictMono_of_deriv_pos (fun x => ?_), fun y => ?_⟩
  · rw [(hd x).deriv]
    linarith [(abs_le.mp (h₁ x)).2]
  · obtain ⟨M, hM⟩ := h₀
    have hm := (abs_nonneg (τ 0)).trans (hM 0)
    have hy : y ∈ Icc (warp τ (y - M)) (warp τ (y + M)) :=
      ⟨by dsimp [warp]; linarith [(abs_le.mp (hM (y - M))).1],
       by dsimp [warp]; linarith [(abs_le.mp (hM (y + M))).2]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (a := y - M) (b := y + M) (by linarith)
      ((continuous_id.sub hτ.continuous).continuousOn) hy
    exact ⟨x, hx⟩

private theorem lintegral_warp_le {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
    (h₁ : ∀ x, |deriv τ x| ≤ 1 / 2) (h₀ : ∃ M, ∀ x, |τ x| ≤ M) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x, g (warp τ x)) ≤ 2 * ∫⁻ x, g x := by
  obtain ⟨hd, hm, hs⟩ := warp_geometry hτ h₁ h₀
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hm.injective.injOn g
  simp only [image_univ, hs.range_eq, Measure.restrict_univ] at h
  rw [h, ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono fun x => ?_
  have hj : 1 / 2 ≤ |1 - deriv τ x| := by
    linarith [(abs_le.mp (h₁ x)).2, le_abs_self (1 - deriv τ x)]
  calc g (warp τ x) = (2 * ENNReal.ofReal (1 / 2)) * g (warp τ x) := by
         rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
         norm_num
    _ ≤ _ := by rw [← mul_assoc]; gcongr

private theorem warp_map_le {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
    (h₁ : ∀ x, |deriv τ x| ≤ 1 / 2) (h₀ : ∃ M, ∀ x, |τ x| ≤ M) :
    volume.map (warp τ) ≤ (2 : ℝ≥0∞) • volume := by
  have hc : Continuous (warp τ) := continuous_id.sub hτ.continuous
  refine Measure.le_iff.mpr fun s hs => ?_
  have h := lintegral_warp_le hτ h₁ h₀ (s.indicator fun _ => 1)
  rw [Measure.map_apply hc.measurable hs, smul_apply, smul_eq_mul]
  simpa only [← indicator_comp_right, Function.comp_def, lintegral_indicator hs,
    lintegral_indicator (hs.preimage hc.measurable), setLIntegral_one] using h

private theorem warp_convolution_diff {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
    (h₁ : ∀ x, |deriv τ x| ≤ 1 / 2) (h₀ : ∃ M, ∀ x, |τ x| ≤ M)
    {f k : ℝ → ℂ} (hf : MemLp f 2 volume) (hk : MemLp k 2 volume) (x y : ℝ) :
    ((f ∘ warp τ) ⋆[mult] k) x - (f ⋆[mult] k) y =
      ∫ u, f (warp τ u) * (k (x - u) - (1 - Complex.ofReal (deriv τ u)) * k (y - warp τ u)) := by
  obtain ⟨hd, hmono, hsurj⟩ := warp_geometry hτ h₁ h₀
  have hc : Continuous (warp τ) := continuous_id.sub hτ.continuous
  have hf' := (hf.of_measure_le_smul (by simp) (warp_map_le hτ h₁ h₀)).comp_of_map hc.aemeasurable
  let g (u : ℝ) := mult (f u) (k (y - u))
  have hgi : Integrable g := ConvolutionExists.of_memLp_memLp (L := mult) hf hk y
  have hj := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (hd u).hasDerivWithinAt) (hmono.monotone.monotoneOn univ) g
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (hd u).hasDerivWithinAt) (hmono.monotone.monotoneOn univ) g
  simp only [image_univ, hsurj.range_eq, Measure.restrict_univ, integrableOn_univ] at hj hi
  change (∫ u, mult (f (warp τ u)) (k (x - u))) - (∫ u, g u) = _
  have hi' : Integrable (fun u => mult (f (warp τ u)) (k (x - u))) :=
    ConvolutionExists.of_memLp_memLp (L := mult) hf' hk x
  rw [hj, ← integral_sub hi' (hi.mp hgi)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [g, mult, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem input_deformation_bound {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
    {T D : ℝ} (h₀ : ∀ x, |τ x| ≤ T) (h₁ : ∀ x, |deriv τ x| ≤ D) (hD : D ≤ 1 / 2)
    {k f : ℝ → ℂ} (hk : ContDiff ℝ 1 k) (hk₂ : MemLp k 2 volume) (hf : MemLp f 2 volume) :
    (∫⁻ x, ‖((f ∘ warp τ) ⋆[mult] k) x - (f ⋆[mult] k) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      (2 * ∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (ENNReal.ofReal D * (∫⁻ u, ‖k u‖ₑ) +
        2 * (ENNReal.ofReal (T + T) * ∫⁻ u, ‖deriv k u‖ₑ)) := by
  let H : ℝ → ℝ≥0∞ := fun r => ∫⁻ u in Icc (-T) T, ‖deriv k (r + u)‖ₑ
  let G (r : ℝ) := ENNReal.ofReal D * ‖k r‖ₑ + 2 * H r
  have hm : Measurable (fun z : ℝ × ℝ => ‖deriv k (z.1 + z.2)‖ₑ) :=
    ((hk.continuous_deriv le_rfl).comp (continuous_fst.add continuous_snd)).measurable.eNorm
  have hH : Measurable H := hm.lintegral_prod_right'
  have hG : Measurable G := (measurable_const.mul hk.continuous.measurable.eNorm).add
    (measurable_const.mul hH)
  have hmass : ∫⁻ r, H r = ENNReal.ofReal (T + T) * ∫⁻ u, ‖deriv k u‖ₑ := by
    dsimp [H]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [lintegral_add_right_eq_self (fun x => ‖deriv k x‖ₑ)]
    simp [Real.volume_Icc, sub_neg_eq_add, mul_comm]
  have h₁' (x : ℝ) := (h₁ x).trans hD
  have hpt (x : ℝ) : ‖((f ∘ warp τ) ⋆[mult] k) x - (f ⋆[mult] k) x‖ₑ ≤
      ∫⁻ u, ‖f (warp τ u)‖ₑ * G (x - u) := by
    rw [warp_convolution_diff hτ h₁' ⟨T, h₀⟩ hf hk₂]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u => ?_)
    rw [eNorm_mul]
    apply mul_le_mul_right _ _
    let A := k (x - u)
    let B := k (x - warp τ u)
    let z := Complex.ofReal (deriv τ u)
    have hz : ‖z‖ₑ ≤ ENNReal.ofReal D := by
      simpa [z, ← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal (h₁ u)
    have hz' : ‖1 - z‖ₑ ≤ 2 := by
      have : 1 - deriv τ u ≤ 2 := by linarith [(abs_le.mp (h₁' u)).1]
      have hpos : 0 ≤ 1 - deriv τ u := by linarith [(abs_le.mp (h₁' u)).2]
      simpa [z, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg hpos] using ENNReal.ofReal_le_ofReal this
    have hAB : ‖A - B‖ₑ ≤ H (x - u) := by
      rw [eNorm_sub_rev]
      simpa [A, B, warp, sub_sub_eq_add_sub, sub_add_eq_add_sub, H, sub_eq_add_neg, add_assoc,
        add_left_comm, add_comm] using shift_envelope hk (x - u) (τ u) T (h₀ u)
    change ‖A - (1 - z) * B‖ₑ ≤ _
    calc _ = ‖z * A + (1 - z) * (A - B)‖ₑ := by congr 1; ring
         _ ≤ ‖z‖ₑ * ‖A‖ₑ + ‖1 - z‖ₑ * ‖A - B‖ₑ := by
           simpa only [eNorm_mul] using eNorm_add_le (z * A) ((1 - z) * (A - B))
         _ ≤ _ := add_le_add (mul_le_mul_left hz _) (mul_le_mul' hz' hAB)
  have hc : Continuous (warp τ) := continuous_id.sub hτ.continuous
  have hf' := (hf.of_measure_le_smul (by simp) (warp_map_le hτ h₁' ⟨T,
    h₀⟩)).comp_of_map hc.aemeasurable
  have hy := YoungConvolution.lintegral_convolution_rpow_le hf'.aestronglyMeasurable.eNorm
    hG.aemeasurable
    (p := 2) (q := 1) (r := 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
  calc _ ≤ (∫⁻ x, (∫⁻ u, ‖f (warp τ u)‖ₑ * G (x - u)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              gcongr with x
              exact hpt x
       _ ≤ (∫⁻ x, ‖f (warp τ x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ∫⁻ r, G r := by
              simpa [lconvolution_def, sub_eq_neg_add] using hy
       _ ≤ _ := by
              dsimp only [G]
              have hmD : Measurable (fun u => ENNReal.ofReal D * ‖k u‖ₑ) :=
                measurable_const.mul hk.continuous.measurable.eNorm
              rw [lintegral_add_left hmD,
                lintegral_const_mul _ hH, lintegral_const_mul _ hk.continuous.measurable.eNorm,
                  hmass]
              exact mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_warp_le hτ h₁' ⟨T, h₀⟩
                (fun x => ‖f x‖ₑ ^ 2)) (by norm_num : 0 ≤ (1 / 2 : ℝ))) _

private theorem relative_kernel_bound {g : ℝ → ℂ} (hg : Differentiable ℝ g) {C : ℝ}
    (h0 : ∀ x, ‖g x‖ ≤ C / (1 + |x|) ^ 3) (h1 : ∀ x, ‖deriv g x‖ ≤ C / (1 + |x|) ^ 3)
    {v w d D : ℝ} (hvw : |v - w| ≤ D * |v|) (hd : |d| ≤ D) (hD : D ≤ 1 / 2) :
    ‖g v - (1 - (d : ℂ)) * g w‖ ≤ 8 * C * D / (1 + |v|) ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (by simpa using h0 0)
  have hD0 := (abs_nonneg d).trans hd
  have hwv : |w - v| ≤ |v| / 2 := by
    rw [abs_sub_comm]; exact hvw.trans (by nlinarith [mul_le_mul_of_nonneg_right hD (abs_nonneg v)])
  let s := Icc (v - |v| / 2) (v + |v| / 2)
  have hvs : v ∈ s := ⟨by linarith [abs_nonneg v], by linarith [abs_nonneg v]⟩
  have hws : w ∈ s := ⟨by linarith [(abs_le.mp hwv).1], by linarith [(abs_le.mp hwv).2]⟩
  have decay (q : ℝ) (hq : q ∈ s) : C / (1 + |q|) ^ 3 ≤ 8 * C / (1 + |v|) ^ 3 := by
    have he : |v - q| ≤ |v| / 2 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hb : 1 + |v| ≤ 2 * (1 + |q|) := by linarith [(abs_sub_abs_le_abs_sub v q).trans he]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|) hb 3
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hp hC using 1; ring
  have hm := (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le
    (fun q _ => hg q) (fun q hq => (h1 q).trans (decay q hq)) hws hvs
  rw [Real.norm_eq_abs] at hm
  calc ‖g v - (1 - (d : ℂ)) * g w‖ = ‖(g v - g w) + (d : ℂ) * g w‖ := by congr 1; ring
    _ ≤ ‖g v - g w‖ + |d| * ‖g w‖ := by
      simpa only [norm_mul, Complex.norm_real,
        Real.norm_eq_abs] using norm_add_le (g v - g w) ((d : ℂ) * g w)
    _ ≤ (8 * C / (1 + |v|) ^ 3) * (D * |v|) + D * (8 * C / (1 + |v|) ^ 3) := by
      exact add_le_add (hm.trans (mul_le_mul_of_nonneg_left hvw (by positivity)))
        (mul_le_mul hd ((h0 w).trans (decay w hws)) (norm_nonneg _) hD0)
    _ = _ := by field_simp; ring

private theorem scaled_decay2_mass {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫⁻ r : ℝ, ENNReal.ofReal (a * b * decay2 (a * r))) = ENNReal.ofReal (b * ∫ t,
      decay2 t) := by
  have hi := (int_decay2.comp_mul_left' ha.ne').const_mul (a * b)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun r => by dsimp [decay2]; positivity)]
  congr 1
  rw [integral_const_mul, Measure.integral_comp_mul_left decay2 a, smul_eq_mul,
    abs_of_pos (inv_pos.mpr ha)]
  field_simp

private theorem per_scale_commutator_bound {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ}
    (h0 : ∀ x, ‖g x‖ ≤ C / (1 + |x|) ^ 3) (h1 : ∀ x, ‖deriv g x‖ ≤ C / (1 + |x|) ^ 3)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) {D : ℝ} (hD : D ≤ 1 / 2)
    (h₁ : ∀ x, |deriv τ x| ≤ D) (h₀ : ∃ M, ∀ x, |τ x| ≤ M)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (j : ℤ) :
    (∫⁻ x, ‖((f ∘ warp τ) ⋆[mult] dilate g j) x - (f ⋆[mult] dilate g j) (warp τ x)‖ₑ ^ 2) ^
      (1 / 2 : ℝ) ≤
      (2 * ∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal ((8 * C * D) * ∫ t, decay2 t) := by
  let a : ℝ := 2 ^ j
  have ha : 0 < a := zpow_pos two_pos j
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (by simpa using h0 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (h₁ 0)
  have hl (x u : ℝ) : |τ x - τ u| ≤ D * |x - u| := by
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ
      (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hτ.differentiable (by norm_num) y)
        (fun y _ => by simpa only [Real.norm_eq_abs] using h₁ y)
      (mem_univ u) (mem_univ x)
  have hk₂ : MemLp (dilate g j) 2 volume := by
    rw [show dilate g j = lowPass g (-j) by funext r; simp only [dilate, lowPass, neg_neg]]
    exact (scaled_kernel_regular hg h0 h1 (-j)).2.1
  let G (r : ℝ) := ENNReal.ofReal (a * (8 * C * D) * decay2 (a * r))
  have hG : Measurable G := by dsimp [G, decay2]; fun_prop
  have hhalf x := (h₁ x).trans hD
  have hc : Continuous (warp τ) := continuous_id.sub hτ.continuous
  have hf' := (hf.of_measure_le_smul (by simp)
    (warp_map_le hτ hhalf h₀)).comp_of_map hc.aemeasurable
  have hpt (x : ℝ) : ‖((f ∘ warp τ) ⋆[mult] dilate g j) x - (f ⋆[mult] dilate g j) (warp τ x)‖ₑ ≤
      ∫⁻ u, ‖f (warp τ u)‖ₑ * G (x - u) := by
    rw [warp_convolution_diff hτ hhalf h₀ hf hk₂]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u => ?_)
    rw [eNorm_mul]
    apply mul_le_mul_right _ _
    have harg : |a * (x - u) - a * (warp τ x - warp τ u)| ≤ D * |a * (x - u)| := by
      rw [show a * (x - u) - a * (warp τ x - warp τ u) = a * (τ x - τ u) by dsimp [warp]; ring,
        abs_mul, abs_mul, abs_of_pos ha, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hl x u) ha.le
    have hrel := relative_kernel_bound (hg.differentiable (by norm_num)) h0 h1 harg (h₁ u) hD
    have hid (r : ℝ) : dilate g j r = (a : ℂ) * g (a * r) := by simp [dilate, a]
    rw [hid, hid, mul_left_comm (1 - Complex.ofReal _) (a : ℂ), ← mul_sub, ← ofReal_norm, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    apply ENNReal.ofReal_le_ofReal
    simpa only [G, decay2, div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hrel ha.le
  have hy := YoungConvolution.lintegral_convolution_rpow_le hf'.aestronglyMeasurable.eNorm
    hG.aemeasurable
    (p := 2) (q := 1) (r := 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
  calc _ ≤ (∫⁻ x, (∫⁻ u, ‖f (warp τ u)‖ₑ * G (x - u)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              gcongr with x
              exact hpt x
       _ ≤ (∫⁻ x, ‖f (warp τ x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ∫⁻ r, G r := by
              simpa [lconvolution_def, sub_eq_neg_add] using hy
       _ ≤ _ := by
              rw [show (∫⁻ r, G r) = _ from scaled_decay2_mass ha (by positivity : 0 ≤ 8 * C * D)]
              exact mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_warp_le hτ hhalf h₀
                (fun x => ‖f x‖ₑ ^ 2)) (by norm_num : 0 ≤ (1 / 2 : ℝ))) _

private theorem modulus_commutator_one_scale {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) :
    ∃ K : ℝ≥0, ∀ j : ℤ, ∀ f : ℝ → ℂ, MemLp f 2 volume → ∀ τ : ℝ → ℝ,
      ContDiff ℝ 2 τ → (∃ M, ∀ x, |τ x| ≤ M) → ∀ D : ℝ, D ≤ 1 / 2 → (∀ x, |deriv τ x| ≤ D) →
      (∫⁻ x, ‖modulusLayer ψ j (f ∘ warp τ) x - modulusLayer ψ j f (warp τ x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        K * ENNReal.ofReal D * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨_, _, hψ, _, ⟨C, hC⟩, _⟩ := hw
  have h0 (x : ℝ) : ‖ψ x‖ ≤ C / (1 + |x|) ^ 3 := by simpa using (hC 0 (by decide) x).1
  have h1 (x : ℝ) : ‖deriv ψ x‖ ≤ C / (1 + |x|) ^ 3 := by simpa using (hC 1 (by decide) x).1
  have hC0 : 0 ≤ C := (norm_nonneg (ψ 0)).trans (by simpa using h0 0)
  let K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (8 * C * (∫ t, decay2 t))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (by simp)).ne ENNReal.ofReal_ne_top
  refine ⟨K.toNNReal, ?_⟩
  intro j f hf τ hτ h₀ D hD h₁
  have key := per_scale_commutator_bound hψ h0 h1 hτ hD h₁ h₀ hf j
  have pt (a b : ℂ) : ‖((‖a‖ : ℝ) : ℂ) - ((‖b‖ : ℝ) : ℂ)‖ₑ ≤ ‖a - b‖ₑ := by
    simp only [← ofReal_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le a b)
  calc _ ≤ (∫⁻ x, ‖((f ∘ warp τ) ⋆[mult] dilate ψ j) x - (f ⋆[mult] dilate ψ j) (warp τ x)‖ₑ ^ 2) ^
           (1 / 2 : ℝ) := by
             gcongr with x
             exact pt _ _
       _ ≤ _ := key.trans_eq (by
             rw [ENNReal.coe_toNNReal hK, ENNReal.mul_rpow_of_nonneg _ _
               (by norm_num : 0 ≤ (1 / 2 : ℝ)),
               show 8 * C * D * (∫ t, decay2 t) = D * (8 * C * (∫ t, decay2 t)) by ring,
               ENNReal.ofReal_mul ((abs_nonneg _).trans (h₁ 0))]
             dsimp [K]
             ac_rfl)


end DeformationEstimates

end

section

open MeasureTheory Set Filter FourierTransform
open MathlibExt.Analysis.Wavelet.Scattering1D
open scoped ENNReal NNReal Convolution ComplexConjugate SchwartzMap ContDiff Topology

-- Plancherel turns the symmetrized frequency partition into contraction of one real-signal layer.
namespace ConcreteLayer

private noncomputable abbrev mult : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ

private def coarse (J : ℤ) : ℕ ≃ ↥((Ioi (-J))ᶜ) :=
  { toFun := fun n => ⟨-J - n, by simp⟩
    invFun := fun j => (-J - j.val).toNat
    left_inv := fun n => by simp
    right_inv := fun j => by
      have hj : j.val ≤ -J := not_lt.mp j.property
      apply Subtype.ext
      change -J - ((-J - j.val).toNat : ℤ) = j.val
      omega }

private noncomputable def pairWeight (ψ : ℝ → ℂ) (j : ℤ) (ξ : ℝ) : ℝ :=
  ‖angularFourier ψ ((2 : ℝ) ^ (-j) * ξ)‖ ^ 2 + ‖angularFourier ψ (-((2 : ℝ) ^ (-j) * ξ))‖ ^ 2

private theorem ae_mul_const {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume := by
  refine ⟨(measurable_const_mul a).aemeasurable, ?_⟩
  rw [Real.map_volume_mul_left ha]
  exact Measure.absolutelyContinuous_of_le_smul le_rfl

private theorem lp_spectrum {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ) :
    ∀ᵐ ξ : ℝ, ‖angularFourier φ ((2 : ℝ) ^ J * ξ)‖ ^ 2 +
        (1 / 2 : ℝ) * ∑' j : {j : ℤ // -J < j}, pairWeight ψ j ξ = 1 ∧
      Summable (fun j : {j : ℤ // -J < j} => pairWeight ψ j ξ) := by
  obtain ⟨_, _, _, _, _, hLP⟩ := hw
  filter_upwards [hLP, (ae_mul_const (zpow_pos two_pos J).ne').ae hLP] with ξ h h'
  let w (j : ℤ) := pairWeight ψ j ξ
  have htot : 1 / 2 * ∑' j, w j = 1 := h.1
  have hs : Summable w := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn, mul_zero] at htot
    exact zero_ne_one htot
  have hsplit := hs.tsum_subtype_add_tsum_subtype_compl (Ioi (-J))
  have hcoarse : ‖angularFourier φ ((2 : ℝ) ^ J * ξ)‖ ^ 2 = (1 / 2 : ℝ) * ∑' j : ↥((Ioi (-J))ᶜ),
    w j := by
    rw [← (coarse J).tsum_eq (fun j => w j.val)]
    convert h'.2 using 1
    congr 1
    apply tsum_congr
    intro n
    change pairWeight ψ (-J - n) ξ = _
    simp only [pairWeight, show -(-J - (n : ℤ)) =
      (n : ℤ) + J by ring, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      zpow_natCast, mul_assoc]
  refine ⟨?_, hs.comp_injective Subtype.coe_injective⟩
  change ‖angularFourier φ _‖ ^ 2 + 1 / 2 * (∑' j : Ioi (-J), w j.val) = 1
  linear_combination hcoarse + hsplit / 2 + htot

private theorem fourier_scale (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => (a : ℂ) * g (a * x)) ξ = 𝓕 g (a⁻¹ * ξ) := by
  let F (y : ℝ) := Complex.exp ((↑(-2 * Real.pi * y * (a⁻¹ * ξ))) * Complex.I) * g y
  have h (x : ℝ) : Complex.exp ((↑(-2 * Real.pi * x * ξ)) * Complex.I) * ((a : ℂ) * g (a * x)) =
    (a : ℂ) * F (a * x) := by
    dsimp [F]
    rw [show -2 * Real.pi * (a * x) * (a⁻¹ * ξ) = -2 * Real.pi * x * ξ by field_simp]
    ring
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, h]
  rw [integral_const_mul, Measure.integral_comp_mul_left F a, abs_of_pos (inv_pos.mpr ha),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_mul]

private theorem fourier_dilate (g : ℝ → ℂ) (j : ℤ) (ξ : ℝ) :
    𝓕 (dilate g j) ξ = angularFourier g ((2 : ℝ) ^ (-j) * (2 * Real.pi * ξ)) := by
  have hd : dilate g j = fun x => (↑((2 : ℝ) ^ j) : ℂ) * g ((2 : ℝ) ^ j * x) := by
    funext x; simp only [dilate, Complex.ofReal_zpow, Complex.ofReal_ofNat]
  rw [hd, fourier_scale g (zpow_pos two_pos _), angularFourier, zpow_neg]
  field_simp

private theorem reflected_fourier_norm {h : ℝ → ℂ} (hr : ∀ x, (h x).im = 0) (ξ : ℝ) :
    ‖𝓕 h (-ξ)‖ = ‖𝓕 h ξ‖ := by
  have hh (x : ℝ) : conj (h x) = h x := Complex.conj_eq_iff_im.mpr (hr x)
  have hconj : 𝓕 h (-ξ) = conj (𝓕 h ξ) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← integral_conj]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [map_mul, hh, ← Complex.exp_conj]
    congr 1
    have hc : conj (2 : ℂ) = 2 := map_ofNat _ _
    simp [Complex.ofReal_mul, mul_assoc, hc]
  rw [hconj, RCLike.norm_conj]

private theorem finite_spectral_bound {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (s : Finset {j : ℤ // -J < j}) : ∀ᵐ ξ : ℝ,
    ‖𝓕 (lowPass φ J) ξ‖ ^ 2 + (1 / 2 : ℝ) * ∑ j ∈ s,
      (‖𝓕 (dilate ψ j) ξ‖ ^ 2 + ‖𝓕 (dilate ψ j) (-ξ)‖ ^ 2) ≤ 1 := by
  have hLP := (ae_mul_const (mul_pos two_pos Real.pi_pos).ne').ae (lp_spectrum hw J)
  filter_upwards [hLP] with ξ h
  have hle := h.2.sum_le_tsum s (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have he : lowPass φ J = dilate φ (-J) := rfl
  rw [he, fourier_dilate, neg_neg]
  apply le_trans _ h.1.le
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by
    simpa only [fourier_dilate, pairWeight, mul_neg] using hle) (by norm_num : 0 ≤ (1 / 2 : ℝ))) _

private noncomputable def energy (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ 2

private theorem energy_of_L2 {f : ℝ → ℂ} (h₂ : MemLp f 2 volume) :
    energy f = ‖h₂.toLp f‖ₑ ^ 2 := by
  rw [Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp)
    (by simp) h₂.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [energy]

private theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (h₁ : Integrable f) : Continuous
    (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h₁)]
  exact (BoundedContinuousFunction.continuous _)

-- Compare the two transforms by testing the tempered distributions, as in the
-- Fourier comparison for the Airy equation in
-- MathlibExt.Analysis.Fourier.AiryKatoSmoothingIdentity.
private theorem classical_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    energy (𝓕 f) = energy f := by
  let F := h₂.toLp f
  have heq : 𝓕 f =ᵐ[volume] (𝓕 F : Lp ℂ 2 volume) := by
    apply ae_eq_of_integral_contDiff_smul_eq (continuous_fourier_of_integrable h₁).locallyIntegrable
      ((Lp.memLp _).locallyIntegrable (by norm_num))
    intro g hg hc
    let φ := (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
    change ∫ x, φ x * 𝓕 f x = ∫ x, φ x * (𝓕 F) x
    calc _ = ∫ x, (𝓕 φ) x * f x := by
              symm
              simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
                (ContinuousLinearMap.mul ℂ ℂ)
                (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner φ.integrable h₁
         _ = (F : 𝓢'(ℝ, ℂ)) (𝓕 φ) := by
              rw [Lp.toTemperedDistribution_apply]
              exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg
                (fun z => (𝓕 φ) x * z) hx.symm)
         _ = _ := by
              rw [← TemperedDistribution.fourier_apply, Lp.fourier_toTemperedDistribution_eq,
                Lp.toTemperedDistribution_apply]
              rfl
  calc energy (𝓕 f) = energy (𝓕 F : Lp ℂ 2 volume) :=
         lintegral_congr_ae (heq.mono fun x hx => congrArg (fun z => ‖z‖ₑ ^ 2) hx)
       _ = ‖𝓕 F‖ₑ ^ 2 := by rw [energy_of_L2 (Lp.memLp _), Lp.toLp_coeFn]
       _ = _ := by rw [← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm, energy_of_L2 h₂]

private theorem conv_memLp {f k : ℝ → ℂ} (hf : MemLp f 2 volume) (hk : Integrable k) :
    MemLp (f ⋆[mult] k) 2 volume := by
  have hm := hf.aestronglyMeasurable.convolution mult hk.aestronglyMeasurable
  have hpt (x : ℝ) : ‖(f ⋆[mult] k) x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖k (x - y)‖ₑ := by
    simpa only [convolution_def, mult, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      eNorm_mul] using
      (eNorm_integral_le_lintegral_eNorm (fun y => f y * k (x - y)))
  have hY := YoungConvolution.lintegral_convolution_rpow_le hf.aestronglyMeasurable.eNorm
    hk.aestronglyMeasurable.eNorm (p := 2) (q := 1) (r := 2) (by norm_num) le_rfl (by norm_num)
      (by norm_num)
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hm]
  have hN := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p :=
    2) (by simp) (by simp) hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat] at hN ⊢
  calc _ ≤ (∫⁻ x, (∫⁻ y, ‖f y‖ₑ * ‖k (x - y)‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
             gcongr with x
             exact hpt x
       _ ≤ eLpNorm f 2 volume * ∫⁻ y, ‖k y‖ₑ := by
             simpa [lconvolution_def, sub_eq_neg_add, hN] using hY
       _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top
         ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hf) hk.hasFiniteIntegral

private theorem int_scaled {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hb : ∀ x,
    ‖g x‖ ≤ C / (1 + |x|) ^ 3)
    (j : ℤ) : Integrable (dilate g j) := by
  have hI := (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r :=
    3) (by norm_num)).const_mul C
  have hgi : Integrable g := hI.mono' hg.aestronglyMeasurable (.of_forall fun x => by
    simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |x|),
      div_eq_mul_inv] using hb x)
  exact (hgi.comp_mul_left' (zpow_pos two_pos j).ne').const_mul _

private theorem conv_energy {f k : ℝ → ℂ} (hf : MemLp f 2 volume) (h₁ : Integrable f)
    (hk : Integrable k) :
    energy (f ⋆[mult] k) = ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 * ‖𝓕 k ξ‖ₑ ^ 2 := by
  rw [← classical_plancherel (h₁.integrable_convolution mult hk) (conv_memLp hf hk)]
  apply lintegral_congr fun ξ => ?_
  rw [show 𝓕 (f ⋆[mult] k) ξ = 𝓕 f ξ * 𝓕 k ξ from Real.fourier_smul_convolution_eq h₁ hk ξ,
    eNorm_mul, mul_pow]

private theorem freq_bound {ψ φ h : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (s : Finset {j : ℤ // -J < j}) (hi : Integrable h) (hr : ∀ x, (h x).im = 0) :
    let W := fun k : ℝ → ℂ => ∫⁻ ξ, ‖𝓕 h ξ‖ₑ ^ 2 * ‖𝓕 k ξ‖ₑ ^ 2
    W (lowPass φ J) + ∑ j ∈ s, W (dilate ψ j) ≤ energy (𝓕 h) := by
  let L := lowPass φ J
  let k := fun j : {j : ℤ // -J < j} => dilate ψ j.val
  let A := fun ξ : ℝ => ‖𝓕 h ξ‖ₑ ^ 2
  let P := fun (g : ℝ → ℂ) (ξ : ℝ) => A ξ * ‖𝓕 g ξ‖ₑ ^ 2
  let q := ENNReal.ofReal (1 / 2)
  have hLP := finite_spectral_bound hw J s
  obtain ⟨_, _, hg, hφ, ⟨C, hC⟩, _⟩ := hw
  have hiK (j) : Integrable (k j) := int_scaled hg.continuous (C :=
    C) (fun x => by simpa using (hC 0 (by decide) x).1) _
  have hiL : Integrable L := int_scaled hφ.continuous (C :=
    C) (fun x => by simpa using (hC 0 (by decide) x).2) (-J)
  have hm {g : ℝ → ℂ} (hig : Integrable g) : Measurable (P g) :=
    ((continuous_fourier_of_integrable hi).measurable.eNorm.pow_const 2).mul
      ((continuous_fourier_of_integrable hig).measurable.eNorm.pow_const 2)
  have hsym (ξ : ℝ) : A (-ξ) = A ξ := by
    simp only [A, ← ofReal_norm, reflected_fourier_norm hr]
  have hs (j) : (∫⁻ ξ, P (k j) ξ) = q * (∫⁻ ξ, P (k j) ξ + P (k j) (-ξ)) := by
    rw [lintegral_add_left (hm (hiK j)), lintegral_neg_eq_self, ← two_mul, ← mul_assoc]
    change _ = (ENNReal.ofReal (1 / 2) * 2) * _
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hpt : ∀ᵐ ξ : ℝ, P L ξ + q * ∑ j ∈ s, (P (k j) ξ + P (k j) (-ξ)) ≤ A ξ := by
    filter_upwards [hLP] with ξ hx
    have hz := ENNReal.ofReal_le_ofReal hx
    simp (disch := first | positivity | (intro i hi; positivity)) only [ENNReal.ofReal_add,
      ENNReal.ofReal_mul,
      ENNReal.ofReal_sum_of_nonneg, ENNReal.ofReal_pow, ofReal_norm, ENNReal.ofReal_one] at hz
    calc _ = A ξ * (‖𝓕 L ξ‖ₑ ^ 2 + q * ∑ j ∈ s, (‖𝓕 (k j) ξ‖ₑ ^ 2 + ‖𝓕 (k j) (-ξ)‖ₑ ^ 2)) := by
               simp only [P, hsym, ← mul_add, ← Finset.mul_sum]
               ring
         _ ≤ _ := by simpa only [mul_one] using mul_le_mul_right hz (A ξ)
  change (∫⁻ ξ, P L ξ) + ∑ j ∈ s, ∫⁻ ξ, P (k j) ξ ≤ ∫⁻ ξ, A ξ
  have he := lintegral_mono_ae hpt
  have hm' (j) : Measurable (fun ξ => P (k j) ξ + P (k j) (-ξ)) :=
    (hm (hiK j)).add ((hm (hiK j)).comp measurable_neg)
  rw [lintegral_add_left (hm hiL), lintegral_const_mul q (Finset.measurable_fun_sum _
    (fun j _ => hm' j)),
    lintegral_finsetSum s (fun j _ => hm' j), Finset.mul_sum] at he
  simpa only [← hs] using he

private theorem scaled_memLp {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hb : ∀ x,
    ‖g x‖ ≤ C / (1 + |x|) ^ 3)
    (j : ℤ) : MemLp (dilate g j) 2 volume := by
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (by simpa using hb 0)
  have hi := int_scaled hg hb j
  have hh (x : ℝ) : ‖dilate g j x‖ ≤ ‖(2 : ℂ) ^ j‖ * C := by
    rw [dilate, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hb _).trans (div_le_self hC (one_le_pow₀
      (by linarith [abs_nonneg ((2 : ℝ) ^ j * x)])))) (norm_nonneg _)
  refine (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2 ?_
  refine (hi.norm.const_mul (‖(2 : ℂ) ^ j‖ * C)).mono' ((hi.aestronglyMeasurable.norm).pow 2)
    (.of_forall fun x => ?_)
  simpa [sq] using mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)

private def box (n : ℕ) : Set ℝ := Icc (-n : ℝ) n

private theorem approx_conv {h k : ℝ → ℂ} (hh : MemLp h 2 volume) (hk : MemLp k 2 volume) (x : ℝ) :
    Tendsto (fun n => ((box n |>.indicator h) ⋆[mult] k) x) atTop (𝓝 ((h ⋆[mult] k) x)) := by
  have hu : ⋃ n, box n = univ := by
    refine eq_univ_iff_forall.mpr fun y => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have hx : Integrable (fun u => mult (h u) (k (x - u))) :=
    ConvolutionExists.of_memLp_memLp mult hh hk x
  have hlim := tendsto_setIntegral_of_monotone (s := box) (fun n => measurableSet_Icc)
    (fun m n hmn => Icc_subset_Icc (neg_le_neg (by exact_mod_cast hmn))
      (by exact_mod_cast hmn)) hx.integrableOn
  rw [hu, setIntegral_univ] at hlim
  refine hlim.congr fun n => ?_
  rw [convolution_def, ← integral_indicator (s := box n) measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases hu : u ∈ box n <;> simp [hu]

private theorem layer_energy {ψ φ h : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    (hh : MemLp h 2 volume)
    (hr : ∀ x, (h x).im = 0) :
    energy (h ⋆[mult] lowPass φ J) + ∑' j : {j : ℤ // -J < j},
      energy (h ⋆[mult] dilate ψ j) ≤ energy h := by
  have hspec := fun s (f : ℝ → ℂ) hi hr => freq_bound (h := f) hw J s hi hr
  obtain ⟨_, _, hg, hφ, ⟨C, hC⟩, _⟩ := hw
  let L := lowPass φ J
  let k := fun j : {j : ℤ // -J < j} => dilate ψ j.val
  have hψb (x : ℝ) : ‖ψ x‖ ≤ C / (1 + |x|) ^ 3 := by simpa using (hC 0 (by decide) x).1
  have hφb (x : ℝ) : ‖φ x‖ ≤ C / (1 + |x|) ^ 3 := by simpa using (hC 0 (by decide) x).2
  have hiK (j) : Integrable (k j) := int_scaled hg.continuous hψb _
  have hiL : Integrable L := int_scaled hφ.continuous hφb (-J)
  have hK₂ (j) : MemLp (k j) 2 volume := scaled_memLp hg.continuous hψb _
  have hL₂ : MemLp L 2 volume := scaled_memLp hφ.continuous hφb (-J)
  let u (n : ℕ) := (box n).indicator h
  have hu₂ (n) : MemLp (u n) 2 volume := hh.indicator measurableSet_Icc.nullMeasurableSet
  have hu₁ (n) : Integrable (u n) := (integrable_indicator_iff measurableSet_Icc).mpr
    ((hh.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  have hur (n x) : ((u n) x).im = 0 := by by_cases hx : x ∈ box n <;> simp [u, hx, hr]
  have huE (n) : energy (u n) ≤ energy h := lintegral_mono fun x => by
    by_cases hx : x ∈ box n <;> simp [u, hx]
  rw [tsum_eq_iSup_sum, ENNReal.add_iSup]
  apply iSup_le fun s => ?_
  let I (f : ℝ → ℂ) (x : ℝ) := ‖(f ⋆[mult] L) x‖ₑ ^ 2 + ∑ j ∈ s, ‖(f ⋆[mult] k j) x‖ₑ ^ 2
  have im {f : ℝ → ℂ} (hf : MemLp f 2 volume) {g : ℝ → ℂ} (hgi : Integrable g) :
      AEMeasurable (fun x => ‖(f ⋆[mult] g) x‖ₑ ^ 2) volume :=
    (hf.aestronglyMeasurable.convolution mult hgi.aestronglyMeasurable).eNorm.pow_const 2
  have hmeas (n) : AEMeasurable (I (u n)) volume := (im (hu₂ n) hiL).add
    (s.aemeasurable_fun_sum (fun j _ => im (hu₂ n) (hiK j)))
  have hI {f : ℝ → ℂ} (hf : MemLp f 2 volume) : ∫⁻ x, I f x =
      energy (f ⋆[mult] L) + ∑ j ∈ s, energy (f ⋆[mult] k j) := by
    dsimp only [I, energy]
    rw [lintegral_add_left' (im hf hiL), lintegral_finsetSum' s (fun j _ => im hf (hiK j))]
  have hn (n) : ∫⁻ x, I (u n) x ≤ energy h := by
    rw [hI (hu₂ n)]
    refine le_trans ?_ (huE n)
    simpa only [conv_energy (hu₂ n) (hu₁ n) hiL, conv_energy (hu₂ n) (hu₁ n) (hiK _), L, k,
      classical_plancherel (hu₁ n) (hu₂ n)] using hspec s (u n) (hu₁ n) (hur n)
  have limsq {g : ℝ → ℂ} (hg₂ : MemLp g 2 volume) (x : ℝ) :
      Tendsto (fun n => ‖(u n ⋆[mult] g) x‖ₑ ^ 2) atTop (𝓝 (‖(h ⋆[mult] g) x‖ₑ ^ 2)) :=
    (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (approx_conv hh hg₂ x).eNorm
  have lim (x : ℝ) : Tendsto (fun n => I (u n) x) atTop (𝓝 (I h x)) :=
    (limsq hL₂ x).add (tendsto_finsetSum s fun j _ => limsq (hK₂ j) x)
  calc _ = ∫⁻ x, I h x := (hI hh).symm
       _ = ∫⁻ x, liminf (fun n => I (u n) x) atTop :=
         lintegral_congr fun x => (lim x).liminf_eq.symm
       _ ≤ _ := (lintegral_liminf_le' hmeas).trans (liminf_le_of_frequently_le
         (Frequently.of_forall hn))

private theorem concrete_layer_contraction {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ)
    {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hr : ∀ x, ((f - g) x).im = 0) :
    energy ((f ⋆[mult] lowPass φ J) - (g ⋆[mult] lowPass φ J)) +
      ∑' j : {j : ℤ // -J < j}, energy (modulusLayer ψ j f - modulusLayer ψ j g) ≤ energy (f - g) :=
        by
  have h := layer_energy hw J (hf.sub hg) hr
  obtain ⟨_, _, hψ, hφ, ⟨C, hC⟩, _⟩ := hw
  have hd {k : ℝ → ℂ} (hk : MemLp k 2 volume) :
      (f ⋆[mult] k) - (g ⋆[mult] k) = ((f - g) ⋆[mult] k) := by
    funext x
    simp only [Pi.sub_apply, convolution_def]
    rw [← integral_sub (ConvolutionExists.of_memLp_memLp mult hf hk x)
      (ConvolutionExists.of_memLp_memLp mult hg hk x)]
    simp only [map_sub, sub_apply]
  rw [hd (k := lowPass φ J) (scaled_memLp hφ.continuous (C :=
    C) (fun x => by simpa using (hC 0 (by decide) x).2) (-J))]
  refine le_trans (add_le_add_right (tsum_le_tsum (fun j => ?_)) _) h
  have hk₂ := scaled_memLp hψ.continuous (C :=
    C) (fun x => by simpa using (hC 0 (by decide) x).1) j.val
  rw [← hd hk₂]
  apply lintegral_mono fun x => ?_
  simp only [modulusLayer, Pi.sub_apply, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs]
  gcongr
  exact abs_norm_sub_norm_le _ _


end ConcreteLayer

end

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Convolution Topology
open MathlibExt.Analysis.Wavelet.Scattering1D

-- Freeze the local dilation at the input point; estimate the Taylor remainder and the frozen kernel
-- separately.
namespace FineRemainder

private theorem displacement_bounds {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ}
    (hd : ∀ x, |deriv τ x| ≤ D) (hh : ∀ x, |iteratedDeriv 2 τ x| ≤ H) (x u : ℝ) :
    |τ x - τ u| ≤ D * |x - u| ∧
    |τ x - τ u - deriv τ u * (x - u)| ≤ (H + 2 * D) * |x - u| * Real.sqrt |x - u| := by
  have d0 := (abs_nonneg _).trans (hd 0)
  have h0 := (abs_nonneg _).trans (hh 0)
  have diff : Differentiable ℝ τ := ht.differentiable (by norm_num)
  have diff' : Differentiable ℝ (deriv τ) := by
    simpa only [iteratedDeriv_one] using ht.differentiable_iteratedDeriv 1 (by norm_num)
  have lip (v w : ℝ) : |τ v - τ w| ≤ D * |v - w| := by
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ
      (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => diff y) (fun y _ => by simpa only [Real.norm_eq_abs] using hd y) (mem_univ w)
        (mem_univ v)
  refine ⟨lip x u, ?_⟩
  have lip' (v w : ℝ) : |deriv τ v - deriv τ w| ≤ H * |v - w| := by
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ
      (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => diff' y) (fun y _ => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hh y)
        (mem_univ w) (mem_univ v)
  let R (v : ℝ) := τ v - τ u - deriv τ u * (v - u)
  have hR (v : ℝ) : HasDerivAt R (deriv τ v - deriv τ u) v := by
    simpa only [R, Pi.sub_def, id_eq, mul_one] using (((diff v).hasDerivAt.sub_const (τ u)).sub
      (((hasDerivAt_id v).sub_const u).const_mul (deriv τ u)))
  have quad : |R x| ≤ H * |x - u| * |x - u| := by
    have h := (convex_uIcc (𝕜 := ℝ) u x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hR v).hasDerivWithinAt) (C := H * |x - u|) ?_ left_mem_uIcc right_mem_uIcc
    · simpa [R, Real.norm_eq_abs] using h
    · intro v hv
      simp only [Real.norm_eq_abs]
      refine (lip' v u).trans (mul_le_mul_of_nonneg_left ?_ h0)
      rcases le_total u x with hl | hl
      · rw [uIcc_of_le hl] at hv
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_nonneg (sub_nonneg.mpr hl)]
        linarith [hv.2]
      · rw [uIcc_of_ge hl] at hv
        rw [abs_of_nonpos (sub_nonpos.mpr hv.2), abs_of_nonpos (sub_nonpos.mpr hl)]
        linarith [hv.1]
  have lin : |R x| ≤ 2 * D * |x - u| := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [lip x u, mul_le_mul_of_nonneg_right (hd u) (abs_nonneg (x - u))]
  by_cases hs : |x - u| ≤ 1
  · have hr : |x - u| ≤ Real.sqrt |x - u| := by
      nlinarith [Real.sq_sqrt (abs_nonneg (x - u)), Real.sqrt_nonneg |x - u|,
        mul_le_mul_of_nonneg_right hs (abs_nonneg (x - u))]
    exact quad.trans (mul_le_mul (by gcongr; linarith) hr (abs_nonneg _) (by positivity))
  · have hr : 1 ≤ Real.sqrt |x - u| := by rw [Real.le_sqrt (by norm_num) (abs_nonneg _)]; linarith
    exact lin.trans (le_trans (by gcongr; linarith : 2 * D * |x - u| ≤ (H + 2 * D) * |x - u|)
      (le_mul_of_one_le_right (by positivity) hr))

private theorem nearby_diff {g : ℝ → ℂ} (hg : Differentiable ℝ g) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, ‖deriv g x‖ ≤ C / (1 + |x|) ^ 3) {v w z : ℝ} (hw : |w - v| ≤ |v| / 2)
      (hz : |z - v| ≤ |v| / 2) :
    ‖g w - g z‖ ≤ 8 * C / (1 + |v|) ^ 3 * |w - z| := by
  let s := Icc (v - |v| / 2) (v + |v| / 2)
  have mem {t : ℝ} (ht : |t - v| ≤ |v| / 2) : t ∈ s :=
    ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have bound (t : ℝ) (ht : t ∈ s) : ‖deriv g t‖ ≤ 8 * C / (1 + |v|) ^ 3 := by
    apply (hd t).trans
    have hdist : |v - t| ≤ |v| / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|)
      (by linarith [(abs_sub_abs_le_abs_sub v t).trans hdist] : 1 + |v| ≤ 2 * (1 + |t|)) 3
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hp hC using 1; ring
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hg t) bound (mem hz) (mem hw)

private noncomputable def envelope (v : ℝ) := (1 + |v|) ^ (-(3 / 2) : ℝ)

private theorem envelope_int : Integrable envelope := by
  unfold envelope
  simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r :=
    3 / 2) (by norm_num))

private theorem envelope_le (v : ℝ) : |v| * Real.sqrt |v| / (1 + |v|) ^ 3 ≤ envelope v := by
  let t := 1 + |v|
  have ht : 0 < t := by dsimp [t]; positivity
  have h : |v| * Real.sqrt |v| ≤ t ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 /
      2 by norm_num, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul (by dsimp [t]; linarith) (Real.sqrt_le_sqrt
      (by dsimp [t]; linarith)) (Real.sqrt_nonneg _) ht.le
  calc _ ≤ t ^ (3 / 2 : ℝ) / t ^ 3 := div_le_div_of_nonneg_right h (pow_nonneg ht.le _)
       _ = t ^ (-(3 / 2) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_sub ht]; norm_num

private noncomputable def remainder (g : ℝ → ℂ) (τ : ℝ → ℝ) (a x u : ℝ) : ℂ :=
  let d := 1 - deriv τ u
  ((a * d : ℝ) : ℂ) * (g (a * d * (x - u)) - g (a * ((x - τ x) - (u - τ u))))

private theorem fine_kernel_bound {g : ℝ → ℂ} (hg : Differentiable ℝ g) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ t, ‖deriv g t‖ ≤ C / (1 + |t|) ^ 3) {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ}
    (hD : D ≤ 1 / 2) (hd : ∀ x, |deriv τ x| ≤ D) (hh : ∀ x, |iteratedDeriv 2 τ x| ≤ H)
    {a : ℝ} (ha : 0 < a) (x u : ℝ) :
    ‖remainder g τ a x u‖ ≤ a * (16 * C * (H + 2 * D) / Real.sqrt a) * envelope (a * (x - u)) := by
  let r := x - u
  let v := a * r
  let w := a * (1 - deriv τ u) * r
  let z := a * ((x - τ x) - (u - τ u))
  obtain ⟨hl, hR⟩ := displacement_bounds ht hd hh x u
  have d0 := (abs_nonneg _).trans (hd 0)
  have h0 := (abs_nonneg _).trans (hh 0)
  have hab : |v| = a * |r| := by rw [abs_mul, abs_of_pos ha]
  have hw : |w - v| ≤ |v| / 2 := by
    rw [show w - v = -((a * r) * deriv τ u) by dsimp [w, v]; ring, abs_neg, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left ((hd u).trans hD) (abs_nonneg v)]
  have hz : |z - v| ≤ |v| / 2 := by
    rw [show z - v = -(a * (τ x - τ
      u)) by dsimp [z, v, r]; ring, abs_neg, abs_mul, abs_of_pos ha, hab]
    exact le_trans (mul_le_mul_of_nonneg_left hl ha.le)
      (by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right hD (mul_nonneg ha.le (abs_nonneg (x -
      u)))])
  have hr : |w - z| ≤ (H + 2 * D) / Real.sqrt a * (|v| * Real.sqrt |v|) := by
    rw [show w - z = a * (τ x - τ u - deriv τ u *
      (x - u)) by dsimp [w, z, r]; ring, abs_mul, abs_of_pos ha, hab, Real.sqrt_mul ha.le]
    refine (mul_le_mul_of_nonneg_left hR ha.le).trans_eq ?_
    dsimp [r]; field_simp
  have hcoef : |1 - deriv τ u| ≤ 2 := by
    apply abs_le.mpr; constructor <;> linarith [(abs_le.mp (hd u)).1, (abs_le.mp (hd u)).2]
  have hpos : 0 ≤ (H + 2 * D) / Real.sqrt a := by positivity
  change ‖((a * (1 - deriv τ u) : ℝ) : ℂ) * (g w - g z)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
  calc _ ≤ (a * 2) * ((8 * C / (1 + |v|) ^ 3) * ((H + 2 * D) / Real.sqrt a *
           (|v| * Real.sqrt |v|))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcoef ha.le) ((nearby_diff hg hC h1 hw hz).trans
              (mul_le_mul_of_nonneg_left hr (by positivity))) (norm_nonneg _) (by positivity)
       _ = (a * (16 * C * (H + 2 * D) / Real.sqrt a)) * (|v| * Real.sqrt |v| / (1 + |v|) ^ 3) := by
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_le v) (by positivity)

private noncomputable def Rop (g : ℝ → ℂ) (τ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ∫ u, f u * remainder g τ a x u

private theorem fine_norm {g : ℝ → ℂ} (hg : Differentiable ℝ g) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ t, ‖deriv g t‖ ≤ C / (1 + |t|) ^ 3) {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ}
    (hD : D ≤ 1 / 2) (hd : ∀ x, |deriv τ x| ≤ D) (hh : ∀ x, |iteratedDeriv 2 τ x| ≤ H)
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (∫⁻ x, ‖Rop g τ a f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (16 * C * (H + 2 * D) * (∫ t,
        envelope t) / Real.sqrt a) := by
  let b := 16 * C * (H + 2 * D) / Real.sqrt a
  have h0 := (abs_nonneg _).trans (hh 0)
  have d0 := (abs_nonneg _).trans (hd 0)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let G (r : ℝ) := ENNReal.ofReal (a * b * envelope (a * r))
  have hG : Measurable G := by dsimp [G, envelope]; fun_prop
  have hmass : (∫⁻ x, G x) = ENNReal.ofReal (b * (∫ t, envelope t)) := by
    have hi := (envelope_int.comp_mul_left' ha.ne').const_mul (a * b)
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun r => by dsimp [envelope]; positivity)]
    congr 1
    rw [integral_const_mul, Measure.integral_comp_mul_left envelope a, smul_eq_mul,
      abs_of_pos (inv_pos.mpr ha)]
    field_simp
  have hpt (x : ℝ) : ‖Rop g τ a f x‖ₑ ≤ ∫⁻ u, ‖f u‖ₑ * G (x - u) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u => ?_)
    rw [eNorm_mul, ← ofReal_norm (remainder g τ a x u)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (fine_kernel_bound hg hC h1 ht hD hd hh ha x u)) _
  have hy := YoungConvolution.lintegral_convolution_rpow_le hf.aestronglyMeasurable.eNorm
    hG.aemeasurable
    (p := 2) (q := 1) (r := 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
  calc _ ≤ (∫⁻ x, (∫⁻ u, ‖f u‖ₑ * G (x - u)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
             gcongr with x
             exact hpt x
       _ ≤ _ := by
         simpa [lconvolution_def, sub_eq_neg_add, hmass, b, div_eq_mul_inv, mul_assoc, mul_comm,
           mul_left_comm] using hy

private theorem fine_square_sum {g : ℝ → ℂ} (hg : Differentiable ℝ g) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ t, ‖deriv g t‖ ≤ C / (1 + |t|) ^ 3) {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ}
    (hD : D ≤ 1 / 2) (hd : ∀ x, |deriv τ x| ≤ D) (hh : ∀ x, |iteratedDeriv 2 τ x| ≤ H)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (∑' j : ℕ, ∫⁻ x, ‖Rop g τ ((2 : ℝ) ^ j) f x‖ₑ ^ 2) ≤
      2 * (∫⁻ x, ‖f x‖ₑ ^ 2) * ENNReal.ofReal (16 * C * (H + 2 * D) * (∫ t, envelope t)) ^ 2 := by
  let b := 16 * C * (H + 2 * D) * (∫ t, envelope t)
  let E := ∫⁻ x, ‖f x‖ₑ ^ 2
  have hb : 0 ≤ b := by
    have h0 := (abs_nonneg _).trans (hh 0)
    have d0 := (abs_nonneg _).trans (hd 0)
    have hi : 0 ≤ ∫ t, envelope t := integral_nonneg (fun t => by dsimp [envelope]; positivity)
    dsimp [b]; positivity
  have hs (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ 2 = z := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hj (j : ℕ) : (∫⁻ x, ‖Rop g τ ((2 : ℝ) ^ j) f x‖ₑ ^ 2) ≤ (E * ENNReal.ofReal b ^ 2) *
    (2⁻¹ : ℝ≥0∞) ^ j := by
    have h := pow_le_pow_left' (fine_norm hg hC h1 ht hD hd hh (pow_pos two_pos j) hf) 2
    simp only [mul_pow, hs] at h
    refine h.trans_eq ?_
    change E * ENNReal.ofReal (b / Real.sqrt (2 ^ j)) ^ 2 = _
    rw [← ENNReal.ofReal_pow (by positivity), div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hb,
        ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow, mul_assoc]
  refine (tsum_le_tsum hj).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hhalf : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by norm_num
  rw [hhalf]
  change E * ENNReal.ofReal b ^ 2 * 2 = 2 * E * ENNReal.ofReal b ^ 2
  ac_rfl

private noncomputable def profile (g : ℝ → ℂ) (d v : ℝ) : ℂ := g v - (1 - d) • g ((1 - d) * v)
private noncomputable def primitive (g : ℝ → ℂ) (d v : ℝ) : ℂ := ∫ y in ((1 - d) * v)..v, g y

private theorem coeff_close {d D : ℝ} (hd : |d| ≤ D) (hD : D ≤ 1 / 2) (v : ℝ) :
    |(1 - d) * v - v| ≤ |v| / 2 := by
  rw [show (1 - d) * v - v = -(d * v) by ring, abs_neg, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right (hd.trans hD) (abs_nonneg v)]

private theorem neighbor_decay {C v t : ℝ} (hC : 0 ≤ C) (ht : |t - v| ≤ |v| / 2) :
    C / (1 + |t|) ^ 3 ≤ 8 * C / (1 + |v|) ^ 3 := by
  have h := (abs_sub_abs_le_abs_sub v t).trans
    (by simpa only [abs_sub_comm v t] using ht : |v - t| ≤ |v| / 2)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|)
    (by linarith : 1 + |v| ≤ 2 * (1 + |t|)) 3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hp hC using 1; ring

private theorem primitive_decay {g : ℝ → ℂ} {C d D : ℝ} (hC : 0 ≤ C) (h0 : ∀ t,
    ‖g t‖ ≤ C / (1 + |t|) ^ 3)
    (hd : |d| ≤ D) (hD : D ≤ 1 / 2) (v : ℝ) : ‖primitive g d v‖ ≤ 8 * C * D / (1 + |v|) ^ 2 := by
  have hw := coeff_close hd hD v
  have hsub : uIcc ((1 - d) * v) v ⊆ Icc (v - |v| / 2) (v + |v| / 2) := uIcc_subset_Icc
    ⟨by linarith [(abs_le.mp hw).1], by linarith [(abs_le.mp hw).2]⟩
    ⟨by linarith [abs_nonneg v], by linarith [abs_nonneg v]⟩
  have hb : ∀ x ∈ uIoc ((1 - d) * v) v, ‖g x‖ ≤ 8 * C / (1 + |v|) ^ 3 := by
    intro x hx
    have hh := hsub (uIoc_subset_uIcc hx)
    exact (h0 x).trans (neighbor_decay hC (abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩))
  have hpos := (abs_nonneg d).trans hd
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
  rw [show v - (1 - d) * v = d * v by ring, abs_mul]
  calc _ ≤ (8 * C / (1 + |v|) ^ 3) * (D * (1 + |v|)) := by gcongr; linarith
       _ = _ := by field_simp

private theorem frozen_profile_bound {g : ℝ → ℂ} (hg : Differentiable ℝ g) {C d D : ℝ}
    (h0 : ∀ t, ‖g t‖ ≤ C / (1 + |t|) ^ 3) (h1 : ∀ t, ‖deriv g t‖ ≤ C / (1 + |t|) ^ 3)
    (hd : |d| ≤ D) (hD : D ≤ 1 / 2) (v : ℝ) : ‖profile g d v‖ ≤ 8 * C * D / (1 + |v|) ^ 2 := by
  have hvw : |v - (1 - d) * v| ≤ D * |v| := by
    rw [show v - (1 - d) * v = d * v by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg v)
  simpa only [profile, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] using
    DeformationEstimates.relative_kernel_bound hg h0 h1 hvw hd hD

private noncomputable def slope (τ : ℝ → ℝ) (s x u : ℝ) :=
    -(1 - deriv τ u) * s - iteratedDeriv 2 τ u * (s * (x - u))
private noncomputable def dProfile (g : ℝ → ℂ) (τ : ℝ → ℝ) (s x u : ℝ) : ℂ :=
  let a := 1 - deriv τ u
  let v := s * (x - u)
  (-s) • deriv g v - (a • (slope τ s x u • deriv g (a * v)) - iteratedDeriv 2 τ u • g (a * v))
private noncomputable def primitiveError (g : ℝ → ℂ) (τ : ℝ → ℝ) (s x u : ℝ) : ℂ :=
  let v := s * (x - u)
  (iteratedDeriv 2 τ u * v) • g ((1 - deriv τ u) * v)

private theorem chain_rules {g : ℝ → ℂ} (hg : Differentiable ℝ g) {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ)
    (s x u : ℝ) :
    HasDerivAt (fun z => profile g (deriv τ z) (s * (x - z))) (dProfile g τ s x u) u ∧
    HasDerivAt (fun z => primitive g (deriv τ z) (s * (x - z)))
      (primitiveError g τ s x u - s • profile g (deriv τ u) (s * (x - u))) u := by
  let D := deriv τ
  let a := fun z => 1 - D z
  let v := fun z => s * (x - z)
  let w := fun z => a z * v z
  have hd : HasDerivAt D (iteratedDeriv 2 τ u) u := by
    have hD := ht.differentiable_iteratedDeriv 1 (by norm_num) u
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero,
      D] using hD.hasDerivAt
  have ha : HasDerivAt a (-iteratedDeriv 2 τ u) u := by
    simpa only [a, Pi.sub_def] using hd.const_sub 1
  have hv : HasDerivAt v (-s) u := by
    simpa only [v, id_eq, mul_neg, mul_one] using ((hasDerivAt_id u).const_sub x).const_mul s
  have hw : HasDerivAt w (slope τ s x u) u := by
    convert (ha.mul hv) using 1
    dsimp [slope, a, v, D]; ring
  have hg₁ := (hg (v u)).hasDerivAt.scomp u hv
  have hg₂ := (hg (w u)).hasDerivAt.scomp u hw
  constructor
  · change HasDerivAt (fun z => g (v z) - a z • g (w z)) _ u
    convert hg₁.sub (ha.smul hg₂) using 1
    · funext z; rfl
    · simp only [dProfile, sub_eq_add_neg, neg_smul, v, w, a, D, Function.comp_apply]
  · let F (t : ℝ) := ∫ y in 0..t, g y
    have hF (t : ℝ) : HasDerivAt F (g t) t :=
      (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have he (z : ℝ) : primitive g (D z) (v z) = F (v z) - F (w z) := by
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.continuous.intervalIntegrable 0 (w z)) (hg.continuous.intervalIntegrable (w z) (v z)))
    change HasDerivAt (fun z => primitive g (D z) (v z)) _ u
    simp_rw [he]
    convert ((hF _).scomp u hv).sub ((hF _).scomp u hw) using 1
    · rfl
    · dsimp only [primitiveError, profile, slope, v, w, a, D]
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_one]
      ring

private theorem frozen_derivative_bounds {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} {D H : ℝ} (hD : D ≤ 1 / 2) (hh : ∀ x, |iteratedDeriv 2 τ x| ≤ H)
    (hd : ∀ x, |deriv τ x| ≤ D) {s : ℝ} (hs : 0 ≤ s) (x u : ℝ) :
    let v := s * (x - u)
    ‖primitiveError g τ s x u‖ ≤ 8 * C * H / (1 + |v|) ^ 2 ∧
    ‖dProfile g τ s x u‖ ≤ 32 * C * (s * D + H) / (1 + |v|) ^ 2 := by
  let a := 1 - deriv τ u
  let v := s * (x - u)
  let w := a * v
  have h0 := fun t => (show ‖g t‖ ≤ _ by simpa using hdec 0 (by decide) t)
  have h1 := fun t => (show ‖deriv g t‖ ≤ _ by simpa using hdec 1 (by decide) t)
  have h2 := fun t => (show ‖deriv (deriv g) t‖ ≤
    _ by simpa [iteratedDeriv_succ] using hdec 2 (by decide) t)
  have hgf : Differentiable ℝ (deriv g) := by
    simpa using hg.differentiable_iteratedDeriv 1 (by norm_num)
  have h0' := (h0 w).trans (neighbor_decay hC (coeff_close (hd u) hD v))
  have h1' := (h1 w).trans (neighbor_decay hC (coeff_close (hd u) hD v))
  have h3 := frozen_profile_bound hgf h1 h2 (hd u) hD v
  have hH := (abs_nonneg _).trans (hh u)
  have hD0 := (abs_nonneg _).trans (hd u)
  have hva : |a| ≤ 2 := abs_le.mpr
    ⟨by dsimp [a]; linarith [(abs_le.mp (hd u)).2], by dsimp [a]; linarith [(abs_le.mp (hd u)).1]⟩
  let P := 1 + |v|
  have hP : 0 < P := by dsimp [P]; positivity
  have h01 : 8 * C / (1 + |v|) ^ 3 ≤ 8 * C / P ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    change P ^ 2 ≤ P ^ 3
    exact pow_le_pow_right₀ (by dsimp [P]; linarith [abs_nonneg v]) (by decide)
  have wtd : |v| * (8 * C / (1 + |v|) ^ 3) ≤ 8 * C / P ^ 2 := by
    calc _ ≤ P * (8 * C / P ^ 3) := by gcongr; dsimp [P]; linarith
         _ = _ := by field_simp
  constructor
  · change ‖(iteratedDeriv 2 τ u * v) • g w‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    apply (mul_le_mul (hh u) ((mul_le_mul_of_nonneg_left h0' (abs_nonneg v)).trans wtd)
      (by positivity) hH).trans_eq
    ring
  · have he : dProfile g τ s x u = -s • profile (deriv g) (deriv τ u) v +
          (-s * a * deriv τ u) • deriv g w + iteratedDeriv 2 τ u • (g w + (a * v) • deriv g w) := by
      dsimp [dProfile, profile, slope, a, v, w]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs]
    have H0 : ‖g w + (a * v) • deriv g w‖ ≤ 3 * (8 * C / P ^ 2) := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
      have H1 := mul_le_mul hva ((mul_le_mul_of_nonneg_left h1' (abs_nonneg v)).trans wtd)
        (by positivity) (by norm_num : 0 ≤ (2 : ℝ))
      linarith [h0'.trans h01]
    have hvP : 1 + s * |x - u| = P := by dsimp [P, v]; rw [abs_mul, abs_of_nonneg hs]
    rw [hvP]
    calc _ ≤ s * (8 * C * D / P ^ 2) + (s * 2 * D) * (8 * C / P ^ 2) + H * (3 * (8 * C / P ^ 2)) :=
             by
               gcongr <;> first | exact hd u | exact hh u | exact h1'.trans h01
         _ ≤ _ := by field_simp; nlinarith [mul_nonneg hC (mul_nonneg hs hD0), mul_nonneg hC hH]

private theorem majorized_product {U V : ℝ → ℂ} {X Y : ℝ → ℝ} {a b : ℝ}
    (hX : ∀ u, 0 ≤ X u) (hab : 0 ≤ a) (hU : ∀ u, ‖U u‖ ≤ a * X u) (hV : ∀ u, ‖V u‖ ≤ b * Y u)
    (hm : AEStronglyMeasurable (U * V) volume) (hi : Integrable (X * Y)) :
    Integrable (U * V) ∧ ‖∫ u, U u * V u‖ ≤ (a * b) * ∫ u, X u * Y u := by
  have hb (u : ℝ) : ‖U u * V u‖ ≤ (a * b) * (X u * Y u) := by
    rw [norm_mul]
    exact (mul_le_mul (hU u) (hV u) (norm_nonneg _) (mul_nonneg hab (hX u))).trans_eq (by ring)
  refine ⟨(hi.const_mul (a * b)).mono' hm (.of_forall hb), ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul (a * b)) (.of_forall hb)

private theorem overlap_bound {g h : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hHf : ContDiff ℝ 2 h)
    {C : ℝ} (hC : 0 ≤ C) (hgdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    (hhdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n h t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ} (hD : D ≤ 1 / 2)
    (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (x y : ℝ) :
    ‖∫ u, profile g (deriv τ u) (a * (x - u)) * profile h (deriv τ u) (b * (y - u))‖ ≤
      320 * C ^ 2 * (D + H) ^ 2 * (a / b) * ∫ u, decay2 (a * (x - u)) * decay2 (b * (y - u)) := by
  let U u := profile g (deriv τ u) (a * (x - u))
  let W u := profile h (deriv τ u) (b * (y - u))
  let V u := primitive h (deriv τ u) (b * (y - u))
  let T := primitiveError h τ b y
  let dU := dProfile g τ a x
  let X u := decay2 (a * (x - u))
  let Y u := decay2 (b * (y - u))
  have hD0 := (abs_nonneg _).trans (hd 0)
  have hH0 := (abs_nonneg _).trans (hh 0)
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have X0 (u : ℝ) : 0 ≤ X u := by dsimp [X, decay2]; positivity
  have Y1 (u : ℝ) : Y u ≤ 1 := by
    dsimp [Y, decay2]; apply inv_le_one_of_one_le₀; exact one_le_pow₀
      (by linarith [abs_nonneg (b * (y - u))])
  have hXY : Integrable (X * Y) := by
    have hx : Integrable X := (int_decay2.comp_mul_left' hapos.ne').comp_sub_left x
    refine hx.mono' (by dsimp [X, Y, decay2]; fun_prop) (.of_forall fun u => ?_)
    change ‖X u * Y u‖ ≤ X u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (X0 _) (by dsimp [Y, decay2]; positivity))]
    exact mul_le_of_le_one_right (X0 _) (Y1 u)
  have hdu (u) : HasDerivAt U (dU u) u := (chain_rules (hg.differentiable (by norm_num)) ht a x u).1
  have hdv (u) : HasDerivAt V (T u - b • W u) u := (chain_rules (hHf.differentiable
    (by norm_num)) ht b y u).2
  have hUb u : ‖U u‖ ≤ (8 * C * D) * X u := by
    simpa only [X, decay2, div_eq_mul_inv] using frozen_profile_bound (hg.differentiable
      (by norm_num))
      (fun t => by simpa using hgdec 0 (by decide) t)
        (fun t => by simpa using hgdec 1 (by decide) t) (hd u) hD (a * (x - u))
  have hVb u : ‖V u‖ ≤ (8 * C * D) * Y u := by
    simpa only [Y, decay2, div_eq_mul_inv] using primitive_decay hC
      (fun t => by simpa using hhdec 0 (by decide) t) (hd u) hD (b * (y - u))
  have hWb u : ‖W u‖ ≤ (8 * C * D) * Y u := by
    simpa only [Y, decay2, div_eq_mul_inv] using frozen_profile_bound (hHf.differentiable
      (by norm_num))
      (fun t => by simpa using hhdec 0 (by decide) t)
        (fun t => by simpa using hhdec 1 (by decide) t) (hd u) hD (b * (y - u))
  have hTb u : ‖T u‖ ≤ (8 * C * H) * Y u := by
    simpa only [Y, decay2, div_eq_mul_inv] using
      (frozen_derivative_bounds hHf hC hhdec hD hh hd hb.le y u).1
  have hDb u : ‖dU u‖ ≤ (32 * C * (a * D + H)) * X u := by
    simpa only [X, decay2, div_eq_mul_inv] using
      (frozen_derivative_bounds hg hC hgdec hD hh hd hapos.le x u).2
  have mU : Continuous U := continuous_iff_continuousAt.mpr fun u => (hdu u).continuousAt
  have mV : Continuous V := continuous_iff_continuousAt.mpr fun u => (hdv u).continuousAt
  have mW : Continuous W := continuous_iff_continuousAt.mpr fun u => (chain_rules
    (hHf.differentiable (by norm_num)) ht b y u).1.continuousAt
  have mD : Measurable dU := by
    rw [show dU = deriv U from funext fun u => (hdu u).deriv.symm]; exact measurable_deriv _
  have mT : Measurable T := by
    have e : T = deriv V + b • W := funext
      fun u => by simp only [Pi.add_apply, Pi.smul_apply, (hdv u).deriv, sub_add_cancel]
    rw [e]; exact (measurable_deriv _).add (mW.measurable.const_smul _)
  have D1 := majorized_product X0 (by positivity) hUb hTb
    (mU.measurable.mul mT).aestronglyMeasurable hXY
  have D2 := majorized_product X0 (by positivity) hDb hVb
    (mD.mul mV.measurable).aestronglyMeasurable hXY
  have D3 := majorized_product X0 (by positivity) hUb hWb (mU.mul mW).aestronglyMeasurable hXY
  have D4 := majorized_product X0 (by positivity) hUb hVb (mU.mul mV).aestronglyMeasurable hXY
  have e : (fun u => U u * (T u - b • W u)) = (U * T) - b • (U * W) := by
    funext u; simp [Complex.real_smul]; ring
  have ib := integral_mul_deriv_eq_deriv_mul_of_integrable (fun u _ => hdu u) (fun u _ => hdv u)
    (show Integrable (fun u => U u * (T u - b • W u)) by rw [e]; exact D1.1.sub (D3.1.smul b)) D2.1
      D4.1
  rw [e] at ib
  change (∫ u, (U * T) u - b • (U * W) u) = _ at ib
  have hiBW : Integrable (fun u => b • (U * W) u) := D3.1.smul b
  rw [integral_sub D1.1 hiBW, integral_smul] at ib
  have ib' : b • (∫ u, U u * W u) = (∫ u, U u * T u) + ∫ u, dU u * V u := by
    change (∫ u, U u * T u) - b • (∫ u, U u * W u) = -(∫ u, dU u * V u) at ib
    linear_combination -ib
  have hnorm := congrArg norm ib'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb] at hnorm
  let I := ∫ u, X u * Y u
  have hI : 0 ≤ I := integral_nonneg (fun u => mul_nonneg (X0 u) (by dsimp [Y, decay2]; positivity))
  change ‖∫ u, U u * W u‖ ≤ 320 * C ^ 2 * (D + H) ^ 2 * (a / b) * I
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [hnorm]
  refine (norm_add_le _ _).trans ((add_le_add D1.2 D2.2).trans ?_)
  change (8 * C * D * (8 * C * H)) * I + (32 * C * (a * D + H) * (8 * C * D)) * I ≤ _
  rw [← add_mul]
  calc _ ≤ (320 * C ^ 2 * (D + H) ^ 2 * a) * I := by
             apply mul_le_mul_of_nonneg_right _ hI
             have hh' : D * H ≤ a * (D * H) := le_mul_of_one_le_left (mul_nonneg hD0 hH0) ha
             nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hh'),
               mul_nonneg (sq_nonneg C) (mul_nonneg hapos.le (sq_nonneg D)),
               mul_nonneg (sq_nonneg C) (mul_nonneg hapos.le (sq_nonneg H)),
               mul_nonneg (sq_nonneg C) (mul_nonneg hapos.le (mul_nonneg hD0 hH0))]
       _ = _ := by field_simp

private noncomputable def shape (a r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a * decay2 (a * r))

private theorem shape_mass {a : ℝ} (ha : 0 < a) : ∫⁻ r, shape a r = ENNReal.ofReal (∫ r,
    decay2 r) := by
  unfold shape
  rw [← ofReal_integral_eq_lintegral_ofReal ((int_decay2.comp_mul_left' ha.ne').const_mul a)
    (.of_forall fun r => by dsimp [decay2]; positivity), integral_const_mul,
    Measure.integral_comp_mul_left decay2 a, smul_eq_mul, abs_of_pos (inv_pos.mpr ha),
    ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem double_shape_mass (L R : ℝ → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R) (x : ℝ) :
    ∫⁻ y, ∫⁻ u, L (x - u) * R (y - u) = (∫⁻ u, L u) * (∫⁻ u, R u) := by
  have hm : Measurable (fun z : ℝ × ℝ => L (x - z.2) * R (z.1 - z.2)) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hi (u : ℝ) : (∫⁻ y, L (x - u) * R (y - u)) = L (x - u) * (∫⁻ r, R r) := by
    rw [lintegral_const_mul'']; · rw [lintegral_sub_right_eq_self]
    exact (hR.comp (measurable_id.sub_const u)).aemeasurable
  simp_rw [hi]
  rw [lintegral_mul_const'' _ (show AEMeasurable (fun u : ℝ => L (x - u)) volume from (hL.comp
    (measurable_const.sub measurable_id)).aemeasurable), lintegral_sub_left_eq_self]

private noncomputable def cross (g h : ℝ → ℂ) (τ : ℝ → ℝ) (a b x y : ℝ) : ℂ :=
  (a * b) • ∫ u, profile g (deriv τ u) (a * (x - u)) * profile h (deriv τ u) (b * (y - u))

private theorem cross_dom {g h : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hHf : ContDiff ℝ 2 h)
    {C : ℝ} (hC : 0 ≤ C) (hgdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    (hhdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n h t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ} (hD : D ≤ 1 / 2)
    (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (x y : ℝ) :
    ‖cross g h τ a b x y‖ₑ ≤ ENNReal.ofReal (320 * C ^ 2 * (D + H) ^ 2 * (a / b)) *
      ∫⁻ u, shape a (x - u) * shape b (y - u) := by
  let K := 320 * C ^ 2 * (D + H) ^ 2 * (a / b)
  let X u := decay2 (a * (x - u))
  let Y u := decay2 (b * (y - u))
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hX (u : ℝ) : 0 ≤ X u := by dsimp [X, decay2]; positivity
  have hY (u : ℝ) : 0 ≤ Y u := by dsimp [Y, decay2]; positivity
  have I : Integrable (fun u => X u * Y u) := by
    have hx : Integrable X := (int_decay2.comp_mul_left' hap.ne').comp_sub_left x
    refine hx.mono' (by dsimp [X, Y, decay2]; fun_prop) (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hX _) (hY _))]
    apply mul_le_of_le_one_right (hX _)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (b * (y - u))]))
  have e (u : ℝ) : shape a (x - u) * shape b (y - u) = ENNReal.ofReal ((a * b) * (X u * Y u)) := by
    rw [shape, shape, ← ENNReal.ofReal_mul (mul_nonneg hap.le (hX u))]
    congr 1; dsimp [X, Y]; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (I.const_mul (a * b)) (.of_forall fun u => mul_nonneg
    (mul_nonneg hap.le hb.le) (mul_nonneg (hX u) (hY u))),
    integral_const_mul, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, cross, norm_smul,
      Real.norm_eq_abs, abs_of_pos (mul_pos hap hb)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (overlap_bound hg hHf hC hgdec hhdec ht hD hd hh ha hb x y)
    (mul_nonneg hap.le hb.le)).trans_eq ?_
  dsimp [X, Y]; ring

private theorem cross_schur {g h : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hHf : ContDiff ℝ 2 h)
    {C : ℝ} (hC : 0 ≤ C) (hgdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    (hhdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n h t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ} (hD : D ≤ 1 / 2)
    (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    let K := ENNReal.ofReal (320 * C ^ 2 * (D + H) ^ 2 * (a / b)) * ENNReal.ofReal (∫ u,
      decay2 u) ^ 2
    (∀ x, ∫⁻ y, ‖cross g h τ a b x y‖ₑ ≤ K) ∧ (∀ y, ∫⁻ x, ‖cross g h τ a b x y‖ₑ ≤ K) := by
  let T := ENNReal.ofReal (320 * C ^ 2 * (D + H) ^ 2 * (a / b))
  let G (x y : ℝ) := ∫⁻ u, shape a (x - u) * shape b (y - u)
  let M := ENNReal.ofReal (∫ u, decay2 u)
  have hS (c : ℝ) : Measurable (shape c) := by unfold shape decay2; fun_prop
  have hdom := cross_dom hg hHf hC hgdec hhdec ht hD hd hh ha hb
  have X (x) : ∫⁻ y, G x y = M ^ 2 := by
    simp only [G, double_shape_mass _ _ (hS _) (hS _), shape_mass (zero_lt_one.trans_le ha),
      shape_mass hb, sq, M]
  have Y (y) : ∫⁻ x, G x y = M ^ 2 := by
    simp only [G, mul_comm (shape a _), double_shape_mass _ _ (hS _) (hS _),
      shape_mass (zero_lt_one.trans_le ha), shape_mass hb, sq, M]
  constructor
  · intro x
    apply (lintegral_mono (hdom x)).trans_eq
    change (∫⁻ y, T * G x y) = _
    rw [lintegral_const_mul' _ _ (by simp [T]), X]
  · intro y
    apply (lintegral_mono (fun x => hdom x y)).trans_eq
    change (∫⁻ x, T * G x y) = _
    rw [lintegral_const_mul' _ _ (by simp [T]), Y]

private theorem kernel_energy_le {K : ℝ → ℝ → ℂ} {c : ℝ≥0} (hm : Measurable (Function.uncurry K))
    (hr : ∀ x, ∫⁻ y, ‖K x y‖ₑ ≤ c) (hc : ∀ y, ∫⁻ x, ‖K x y‖ₑ ≤ c)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, ‖∫ y, K x y * f y‖ₑ ^ 2) ≤ (c : ℝ≥0∞) ^ 2 * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  let F := hf.mk f
  have eqf : f =ᵐ[volume] F := hf.ae_eq_mk
  have p (x) : ‖∫ y, K x y * f y‖ₑ ≤ ∫⁻ y, ‖K x y‖ₑ * ‖F y‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [eqf] with y hy using by simp only [hy, eNorm_mul]
  have hSchur := lintegral_lintegral_mul_sq_le_of_kernel_bound (volume : Measure ℝ) volume
    (fun y x => ‖K x y‖₊) (fun y => ‖F y‖₊) c
      (hm.comp measurable_swap).nnNorm hf.stronglyMeasurable_mk.measurable.nnNorm
    hr hc
  have ef : (∫⁻ y, ‖f y‖ₑ ^ 2) = ∫⁻ y,
    ‖F y‖ₑ ^ 2 := lintegral_congr_ae (eqf.mono fun y hy => congrArg (fun z => ‖z‖ₑ ^ 2) hy)
  rw [ef]
  calc _ ≤ (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖F y‖ₑ) ^ 2) := lintegral_mono fun x => pow_le_pow_left' (p x) 2
       _ ≤ _ := by simpa only [eNorm_eq_nnNorm, ENNReal.rpow_two] using hSchur

private theorem cross_operator_bound {g h : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hHf : ContDiff ℝ 2 h)
    {C : ℝ} (hC : 0 ≤ C) (hgdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    (hhdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n h t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ} (hD : D ≤ 1 / 2)
    (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    let K := ENNReal.ofReal (320 * C ^ 2 * (D + H) ^ 2 * (a / b)) * ENNReal.ofReal (∫ u,
      decay2 u) ^ 2
    (∫⁻ x, ‖∫ y, cross g h τ a b x y * f y‖ₑ ^ 2) ≤ K ^ 2 * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  let K := ENNReal.ofReal (320 * C ^ 2 * (D + H) ^ 2 * (a / b)) * ENNReal.ofReal (∫ u, decay2 u) ^ 2
  have hK : K ≠ ∞ := by dsimp [K]; finiteness
  have hm : Measurable (Function.uncurry (cross g h τ a b)) := by
    change Measurable (fun z : ℝ × ℝ => (a * b) • ∫ u,
      profile g (deriv τ u) (a * (z.1 - u)) * profile h (deriv τ u) (b * (z.2 - u)))
    change Measurable ((a * b) • (fun z : ℝ × ℝ => ∫ u,
      profile g (deriv τ u) (a * (z.1 - u)) * profile h (deriv τ u) (b * (z.2 - u))))
    refine Measurable.const_smul ?_ (a * b)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    dsimp only [Function.uncurry, profile]
    have hg' := hg.continuous.measurable
    have hh' := hHf.continuous.measurable
    have hd' := (ht.continuous_deriv (by norm_num)).measurable
    fun_prop
  obtain ⟨hr, hc⟩ := cross_schur hg hHf hC hgdec hhdec ht hD hd hh ha hb
  have e := ENNReal.coe_toNNReal hK
  exact (kernel_energy_le (c := K.toNNReal) hm (fun x => e.symm ▸ hr x)
    (fun y => e.symm ▸ hc y) hf.aestronglyMeasurable).trans_eq (by rw [e])

private noncomputable def frozen (g : ℝ → ℂ) (τ : ℝ → ℝ) (a x u : ℝ) : ℂ :=
  (a : ℂ) * profile g (deriv τ u) (a * (x - u))

private theorem cross_comp {g h : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hHf : ContDiff ℝ 2 h)
    {C : ℝ} (hC : 0 ≤ C) (hgdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    (hhdec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n h t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D : ℝ} (hD : D ≤ 1 / 2) (hd : ∀ u, |deriv τ u| ≤ D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    (∫ u, frozen g τ a x u * ∫ y, frozen h τ b y u * f y) = ∫ y, cross g h τ a b x y * f y := by
  let A := frozen g τ a x
  let B y u := frozen h τ b y u
  let V u := decay2 (a * (x - u))
  have d0 := (abs_nonneg _).trans (hd 0)
  have hA (u) : ‖A u‖ ≤ (a * 8 * C * D) * V u := by
    have hp := frozen_profile_bound (hg.differentiable (by norm_num))
      (fun t => by simpa using hgdec 0 (by decide) t)
      (fun t => by simpa using hgdec 1 (by decide) t) (hd u) hD (a * (x - u))
    simpa only [A, V, frozen, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      div_eq_mul_inv, decay2, mul_assoc] using mul_le_mul_of_nonneg_left hp ha.le
  have hB (y u) : ‖B y u‖ ≤ b * 8 * C * D := by
    have hp := frozen_profile_bound (hHf.differentiable (by norm_num))
      (fun t => by simpa using hhdec 0 (by decide) t)
      (fun t => by simpa using hhdec 1 (by decide) t) (hd u) hD (b * (y - u))
    have hw := hp.trans (div_le_self (by positivity) (one_le_pow₀
      (by linarith [abs_nonneg (b * (y - u))])))
    simpa only [B, frozen, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
      mul_assoc] using mul_le_mul_of_nonneg_left hw hb.le
  have mAB : Measurable (fun z : ℝ × ℝ => A z.1 * B z.2 z.1) := by
    dsimp [A, B, frozen, profile]
    have ht' := (ht.continuous_deriv (by norm_num)).measurable
    have hg' := hg.continuous.measurable
    have hh' := hHf.continuous.measurable
    fun_prop
  have hi : Integrable V := (int_decay2.comp_mul_left' ha.ne').comp_sub_left x
  have hprod : Integrable (fun z : ℝ × ℝ => (A z.1 * B z.2 z.1) * f z.2) (volume.prod volume) := by
    apply ((hi.mul_prod hf.norm).const_mul ((a * 8 * C * D) * (b * 8 * C * D))).mono'
      (mAB.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    filter_upwards with z
    change ‖(A z.1 * B z.2 z.1) * f z.2‖ ≤ ((a * 8 * C * D) * (b * 8 * C * D)) * (V z.1 * ‖f z.2‖)
    simp only [norm_mul]
    have := mul_le_mul_of_nonneg_right (mul_le_mul (hA z.1) (hB z.2 z.1) (norm_nonneg _)
      (by dsimp [V, decay2]; positivity)) (norm_nonneg (f z.2))
    convert this using 1; ring
  have prodEq (y : ℝ) : (∫ u, A u * B y u) = cross g h τ a b x y := by
    simp only [A, B, frozen, cross, Complex.real_smul, Complex.ofReal_mul, ← integral_const_mul]
    apply integral_congr_ae (.of_forall fun u => ?_)
    ring
  calc _ = ∫ u, ∫ y, (A u * B y u) * f y := by
             apply integral_congr_ae (.of_forall fun u => ?_)
             simpa only [mul_assoc] using (integral_const_mul (A u) (fun y => B y u * f y)).symm
       _ = ∫ y, ∫ u, (A u * B y u) * f y := integral_integral_swap hprod
       _ = _ := by simp_rw [integral_mul_const, prodEq]


end FineRemainder

end

section

-- Pair adjacent factors in two ways to bound arbitrary powers of a finite sum of self-adjoint
-- operators.
namespace ScatteringCotlar

variable {ι E : Type*} [NormedRing E] [NormOneClass E]

private def word (Q : ι → E) : {n : ℕ} → (Fin n → ι) → E
  | 0, _ => 1
  | _ + 1, p => Q (p 0) * word Q (Fin.tail p)

private def weight (b : ι → ι → ℝ) (i : ι) : {n : ℕ} → (Fin n → ι) → ℝ
  | 0, _ => 1
  | _ + 1, p => b i (p 0) * weight b (p 0) (Fin.tail p)

private theorem weight_nn {b : ι → ι → ℝ} (hn : ∀ i j, 0 ≤ b i j) (i : ι) {n} (p : Fin n → ι) :
    0 ≤ weight b i p := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (hn i _) (ih _ _)

private theorem staggered (Q : ι → E) (b : ι → ι → ℝ) {M : ℝ} (hM : ∀ i, ‖Q i‖ ≤ M)
    (hp : ∀ i j, ‖Q i * Q j‖ ≤ b i j ^ 2) (i : ι) {n : ℕ} (p : Fin n → ι) :
    ‖Q i * word Q p‖ * ‖word Q p‖ ≤ M * weight b i p ^ 2 := by
  induction n generalizing i with
  | zero => simpa [word, weight] using hM i
  | succ n ih =>
    let j := p 0
    let w := word Q (Fin.tail p)
    change ‖Q i * (Q j * w)‖ * ‖Q j * w‖ ≤ M * (b i j * weight b j (Fin.tail p)) ^ 2
    rw [← mul_assoc (Q i), mul_pow]
    calc _ ≤ (b i j ^ 2 * ‖w‖) * ‖Q j * w‖ := by
             apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
             exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hp i j) (norm_nonneg _))
         _ = b i j ^ 2 * (‖Q j * w‖ * ‖w‖) := by ring
         _ ≤ _ := by
             rw [mul_left_comm M]
             apply mul_le_mul_of_nonneg_left (ih j _) (sq_nonneg _)

private theorem word_le (Q : ι → E) (b : ι → ι → ℝ) {M : ℝ} (hm : 0 ≤ M) (hn : ∀ i j, 0 ≤ b i j)
    (hM : ∀ i, ‖Q i‖ ≤ M) (hp : ∀ i j, ‖Q i * Q j‖ ≤ b i j ^ 2) (i : ι) {n} (p : Fin n → ι) :
    ‖Q i * word Q p‖ ≤ M * weight b i p := by
  have a := (norm_mul_le (Q i) (word Q p)).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  have c := staggered Q b hM hp i p
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hm (weight_nn hn _ _)) two_ne_zero).mp
  calc ‖Q i * word Q p‖ ^ 2 ≤ M * (‖Q i * word Q p‖ * ‖word Q p‖) := by
             simpa only [sq, mul_left_comm, mul_comm,
               mul_assoc] using mul_le_mul_of_nonneg_left a (norm_nonneg (Q i * word Q p))
       _ ≤ _ := by
         simpa only [sq, mul_left_comm, mul_comm, mul_assoc] using mul_le_mul_of_nonneg_left c hm

private theorem sum_cons {A : Type*} [AddCommMonoid A] [Fintype ι] {n : ℕ}
    (F : (Fin (n + 1) → ι) → A) : ∑ p, F p = ∑ i, ∑ q : Fin n → ι, F (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]; rfl

private theorem sum_weight [Fintype ι] (b : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ b i j) {B : ℝ}
    (hB : 0 ≤ B) (hs : ∀ i, ∑ j, b i j ≤ B) (n : ℕ) (i : ι) :
    ∑ p : Fin n → ι, weight b i p ≤ B ^ n := by
  classical
  induction n generalizing i with
  | zero => simp [weight]
  | succ n ih =>
    rw [sum_cons, pow_succ']
    simp only [weight, Fin.cons_zero, Fin.tail_cons]
    simp_rw [← Finset.mul_sum]
    calc _ ≤ ∑ j, b i j * B ^ n := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j)
             (hn _ _)
         _ ≤ _ := by
           rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hs _) (pow_nonneg hB _)

omit [NormOneClass E] in
private theorem sum_word [Fintype ι] (Q : ι → E) (n : ℕ) :
    ∑ p : Fin n → ι, word Q p = (∑ i, Q i) ^ n := by
  classical
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_cons, pow_succ']
    simp only [word, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, ← Finset.sum_mul]

private theorem cotlar_selfadjoint [Fintype ι] [StarRing E] [CStarRing E]
    (Q : ι → E) (b : ι → ι → ℝ) (ha : ∀ i, IsSelfAdjoint (Q i))
    {M B : ℝ} (hm : 0 ≤ M) (hb : 0 < B) (hn : ∀ i j, 0 ≤ b i j)
    (hM : ∀ i, ‖Q i‖ ≤ M) (hp : ∀ i j, ‖Q i * Q j‖ ≤ b i j ^ 2) (hr : ∀ i, ∑ j, b i j ≤ B) :
    ‖∑ i, Q i‖ ≤ B := by
  classical
  let S := ∑ i, Q i
  have hS : IsSelfAdjoint S := by simp only [S, IsSelfAdjoint, star_sum, (ha _).star_eq]
  have hpow (n : ℕ) : ‖S ^ (n + 1)‖ ≤ (Fintype.card ι * M) * B ^ n := by
    rw [show S ^ (n + 1) = _ from (sum_word Q (n + 1)).symm, sum_cons]
    simp only [word, Fin.cons_zero, Fin.tail_cons]
    calc _ ≤ ∑ i, ∑ p : Fin n → ι, ‖Q i * word Q p‖ :=
               (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
         _ ≤ ∑ i, ∑ p : Fin n → ι, M * weight b i p :=
               Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => word_le Q b hm hn hM hp i p
         _ ≤ ∑ _i : ι, M * B ^ n := by
               apply Finset.sum_le_sum fun i _ => ?_
               rw [← Finset.mul_sum]
               exact mul_le_mul_of_nonneg_left (sum_weight b hn hb.le hr n i) hm
         _ = _ := by simp [mul_assoc]
  by_contra! hbad
  have hratio : 1 < ‖S‖ / B := (one_lt_div hb).mpr hbad
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (Fintype.card ι * M / B) hratio
  let k := 2 ^ n - 1
  have hk : k + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hbound := hpow k
  rw [hk, hS.norm_pow_two_pow] at hbound
  have hratio' : (‖S‖ / B) ^ (2 ^ n) ≤ Fintype.card ι * M / B := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hb _) hb]
    calc _ ≤ (Fintype.card ι * M * B ^ k) * B := mul_le_mul_of_nonneg_right hbound hb.le
         _ = _ := by rw [← hk, pow_succ, mul_assoc]
  exact hn'.not_ge ((pow_le_pow_right₀ hratio.le (Nat.lt_two_pow_self.le)).trans hratio')


end ScatteringCotlar

end

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal SchwartzMap ComplexConjugate InnerProductSpace Topology

-- Realize bounded integral kernels on complex L² and identify their adjoints by density.
namespace KernelOperator

private abbrev Ltwo : Type := Lp ℂ 2 (volume : Measure ℝ)
private noncomputable abbrev E (f : ℝ → ℂ) := ∫⁻ x, ‖f x‖ₑ ^ 2
private noncomputable def action (k : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) := ∫ y, k x y * f y

private structure Data (k : ℝ → ℝ → ℂ) (m : ℝ≥0) : Prop where
  meas : Measurable (Function.uncurry k)
  bound : ∃ B : ℝ, ∀ x y, ‖k x y‖ ≤ B
  row : ∀ x, ∫⁻ y, ‖k x y‖ₑ ≤ m
  col : ∀ y, ∫⁻ x, ‖k x y‖ₑ ≤ m

private theorem row_mem {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) (x : ℝ) : MemLp (k x) 2 volume :=
    by
  have hm : Measurable (k x) := hk.meas.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (k x) := ⟨hm.aestronglyMeasurable, (hk.row x).trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨B, hB⟩ := hk.bound
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  refine (hi.norm.const_mul B).mono' (by fun_prop) (.of_forall fun y => ?_)
  simpa [sq] using mul_le_mul_of_nonneg_right (hB x y) (norm_nonneg (k x y))

private theorem action_congr (k : ℝ → ℝ → ℂ) {f g : ℝ → ℂ}
    (h : f =ᵐ[volume] g) : action k f = action k g :=
  funext fun x => integral_congr_ae (h.mono fun y hy => congrArg (k x y * ·) hy)

private theorem action_meas {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    Measurable (action k f) := by
  rw [action_congr k hf.ae_eq_mk]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (hk.meas.mul (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)).stronglyMeasurable

private theorem lp_square {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    (eLpNorm f 2 volume) ^ 2 = E f := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num [E]

private theorem act_bound {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    eLpNorm (action k f) 2 volume ≤ m * eLpNorm f 2 volume := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simp only [ENNReal.rpow_two]
  rw [lp_square (action_meas hk hf.aestronglyMeasurable).aestronglyMeasurable, mul_pow,
    lp_square hf.aestronglyMeasurable]
  exact FineRemainder.kernel_energy_le hk.meas hk.row hk.col hf.aestronglyMeasurable

private theorem act_mem {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (action k f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    ((act_bound hk hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hf)))

private noncomputable def op {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) : Ltwo →L[ℂ] Ltwo := by
  let A (f : Ltwo) := (act_mem hk (Lp.memLp f)).toLp (action k f)
  have coeA (f : Ltwo) : ⇑(A f) =ᵐ[volume] action k f := (act_mem hk (Lp.memLp f)).coeFn_toLp
  let T : Ltwo →ₗ[ℂ] Ltwo :=
    { toFun := A
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [coeA (f + g), Lp.coeFn_add (A f) (A g), coeA f, coeA g] with x hab hs ha hb
        rw [hab, hs, Pi.add_apply, ha, hb, action_congr k (Lp.coeFn_add f g)]
        change (∫ y, k x y * (f y + g y)) = _
        simp_rw [mul_add]
        exact integral_add ((row_mem hk x).integrable_mul (Lp.memLp f))
          ((row_mem hk x).integrable_mul (Lp.memLp g))
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [coeA (c • f), Lp.coeFn_smul c (A f), coeA f] with x hx hsm hA
        simp only [RingHom.id_apply]
        rw [hx, hsm, Pi.smul_apply, hA, action_congr k (Lp.coeFn_smul c f)]
        change (∫ y, k x y * (c * f y)) = c * ∫ y, k x y * f y
        simp_rw [mul_left_comm (k x _) c, integral_const_mul] }
  apply T.mkContinuous m
  intro f
  change ‖(act_mem hk (Lp.memLp f)).toLp (action k f)‖ ≤ (m : ℝ) * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def f]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top f).ne)
    (act_bound hk (Lp.memLp f))
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h

private theorem op_coe {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) (f : Ltwo) :
    ⇑(op hk f) =ᵐ[volume] action k f := (act_mem hk (Lp.memLp f)).coeFn_toLp

private theorem op_norm {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) : ‖op hk‖ ≤ m := by
  refine (op hk).opNorm_le_bound m.coe_nonneg fun f => ?_
  change ‖(act_mem hk (Lp.memLp f)).toLp (action k f)‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def f]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top f).ne)
    (act_bound hk (Lp.memLp f))
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h

private noncomputable def tr (k : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := conj (k y x)

private theorem tr_data {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) : Data (tr k) m := by
  obtain ⟨B, hB⟩ := hk.bound
  exact ⟨Complex.conjCLE.continuous.measurable.comp (hk.meas.comp measurable_swap),
    ⟨B, fun x y => by simpa only [tr, RCLike.norm_conj] using hB y x⟩,
    fun x => by simpa only [tr, ← ofReal_norm, RCLike.norm_conj] using hk.col x,
    fun y => by simpa only [tr, ← ofReal_norm, RCLike.norm_conj] using hk.row y⟩

private theorem adjoint_pairing {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) (f g : Ltwo)
    (hf : Integrable (⇑f)) (hg : Integrable (⇑g)) :
    ⟪op (tr_data hk) f, g⟫_ℂ = ⟪f, op hk g⟫_ℂ := by
  obtain ⟨B, hB⟩ := hk.bound
  have hprod : Integrable (fun z : ℝ × ℝ => k z.2 z.1 * g z.1 * conj (f z.2))
    (volume.prod volume) := by
    apply ((hg.norm.mul_prod hf.norm).const_mul B).mono'
    · exact ((hk.meas.comp measurable_swap).aestronglyMeasurable.mul
        hg.aestronglyMeasurable.comp_fst).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_snd)
    · filter_upwards with z
      change ‖k z.2 z.1 * g z.1 * conj (f z.2)‖ ≤ B * (‖g z.1‖ * ‖f z.2‖)
      rw [norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc]
      gcongr; apply hB
  rw [L2.inner_def, L2.inner_def]
  calc _ = ∫ u, ∫ x, k x u * g u * conj (f x) := by
             apply integral_congr_ae
             filter_upwards [op_coe (tr_data hk) f] with u hu
             rw [RCLike.inner_apply, hu, action, ← integral_conj, ← integral_const_mul]
             refine integral_congr_ae (.of_forall fun x => ?_)
             simp only [tr, map_mul, Complex.conj_conj]; ring
       _ = ∫ x, ∫ u, k x u * g u * conj (f x) := integral_integral_swap hprod
       _ = _ := by
             apply integral_congr_ae
             filter_upwards [op_coe hk g] with x hx
             rw [integral_mul_const, RCLike.inner_apply, hx]; rfl

private theorem dense_L1 {P : Ltwo → Prop} (hP : IsClosed {f | P f}) (h : ∀ f : Ltwo,
    Integrable (⇑f) → P f) (f : Ltwo) : P f := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ :=
    volume) (by simp)).induction_on
    (p := P) f hP (fun g => h _ ?_)
  rw [SchwartzMap.toLpCLM_apply]
  exact g.integrable.congr (g.coeFn_toLp (p := 2) (by norm_num)).symm

private theorem op_adjoint {k : ℝ → ℝ → ℂ} {m : ℝ≥0} (hk : Data k m) :
    (op hk).adjoint = op (tr_data hk) := by
  symm
  apply ((op (tr_data hk)).eq_adjoint_iff (op hk)).mpr
  intro f g
  apply dense_L1 (P := fun f => ⟪op (tr_data hk) f, g⟫_ℂ = ⟪f,
    op hk g⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) _ f
  intro f hf
  exact dense_L1 (P := fun g => ⟪op (tr_data hk) f, g⟫_ℂ = ⟪f,
    op hk g⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) (adjoint_pairing hk f · hf) g

end KernelOperator

end

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Topology

-- Apply almost orthogonality to the positive operators Aⱼ* Aⱼ on finite sets of scales.
namespace DyadicDeformation
open KernelOperator FineRemainder

private noncomputable abbrev mass := ∫ u, decay2 u
private theorem mass_nn : 0 ≤ mass := integral_nonneg (fun x => by dsimp [decay2]; positivity)

private theorem frozenData {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D : ℝ} (hD : D ≤ 1 / 2) (hd : ∀ u, |deriv τ u| ≤ D)
    {a : ℝ} (ha : 0 < a) : Data (frozen g τ a) (8 * C * mass * D).toNNReal := by
  have d0 := (abs_nonneg _).trans (hd 0)
  have m0 := mass_nn
  have H (x u : ℝ) : ‖frozen g τ a x u‖ ≤ (8 * C * D) * (a * decay2 (a * (x - u))) := by
    have h := frozen_profile_bound (hg.differentiable (by norm_num))
      (fun t => by simpa using dec 0 (by decide) t) (fun t => by simpa using dec 1 (by decide) t)
      (hd u) hD (a * (x - u))
    rw [frozen, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    simpa only [mul_comm, mul_assoc, mul_left_comm, decay2,
      div_eq_mul_inv] using mul_le_mul_of_nonneg_left h ha.le
  have hE (x u : ℝ) : ‖frozen g τ a x u‖ₑ ≤ ENNReal.ofReal (8 * C * D) * shape a (x - u) := by
    simpa only [ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * C * D),
      shape] using ENNReal.ofReal_le_ofReal (H x u)
  have hm : ENNReal.ofReal (8 * C * D) * ENNReal.ofReal mass = ↑(8 * C * mass * D).toNNReal := by
    change ENNReal.ofReal (8 * C * D) * ENNReal.ofReal mass = ENNReal.ofReal (8 * C * mass * D)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine ⟨?_, ⟨8 * C * D * a, ?_⟩, ?_, ?_⟩
  · change Measurable (fun z : ℝ × ℝ => (a : ℂ) * profile g (deriv τ z.2) (a * (z.1 - z.2)))
    dsimp only [profile]
    have hm := hg.continuous.measurable
    have ht' := (ht.continuous_deriv (by norm_num)).measurable
    fun_prop
  · intro x y
    apply (H x y).trans
    rw [← mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (a * (x - y))]))
  · intro x
    apply (lintegral_mono (hE x)).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self,
      shape_mass ha]; exact hm
  · intro u
    apply (lintegral_mono (fun x => hE x u)).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self,
      shape_mass ha]; exact hm

private theorem conj_deriv {g : ℝ → ℂ} (hg : Differentiable ℝ g) :
    deriv (fun x => conj (g x)) = fun x => conj (deriv g x) := by
  funext x
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hg x).hasDerivAt).deriv

private theorem conj_decay {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ}
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3) :
    ContDiff ℝ 2 (fun x => conj (g x)) ∧
    ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n (fun x => conj (g x)) t‖ ≤ C / (1 + |t|) ^ 3 := by
  refine ⟨Complex.conjCLE.contDiff.comp hg, ?_⟩
  have d1 := conj_deriv (hg.differentiable (by norm_num))
  have d2 := conj_deriv (g := deriv g)
    (by simpa using hg.differentiable_iteratedDeriv 1 (by norm_num))
  intro n hn t
  have h := dec n hn t
  interval_cases n <;> simpa [iteratedDeriv_succ, d1, d2] using h

private theorem cross_mul_adjoint {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ} (hD : D ≤ 1 / 2)
    (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    let A := op (frozenData hg hC dec ht hD hd (zero_lt_one.trans_le ha))
    let B := op (frozenData hg hC dec ht hD hd hb)
    ‖A * star B‖ ≤ 320 * C ^ 2 * (D + H) ^ 2 * (a / b) * mass ^ 2 := by
  let ap := zero_lt_one.trans_le ha
  let ka := frozenData hg hC dec ht hD hd ap
  let kb := frozenData hg hC dec ht hD hd hb
  let B := op kb
  let T := op ka * star B
  let R := 320 * C ^ 2 * (D + H) ^ 2 * (a / b) * mass ^ 2
  have R0 : 0 ≤ R := by dsimp [R]; positivity
  apply T.opNorm_le_bound R0 fun f => ?_
  apply dense_L1 (P := fun f => ‖T f‖ ≤ R * ‖f‖) (isClosed_le (by fun_prop) (by fun_prop)) _ f
  intro f hf
  let g' (x : ℝ) := conj (g x)
  obtain ⟨hg', dec'⟩ := conj_decay hg dec
  have htr (u y : ℝ) : tr (frozen g τ b) u y = frozen g' τ b y u := by
    simp only [tr, frozen, profile, g', map_mul, map_sub, Complex.real_smul, Complex.conj_ofReal]
  have hA : ⇑(T f) =ᵐ[volume] fun x => ∫ y, cross g g' τ a b x y * f y := by
    change ⇑(op ka ((star B) f)) =ᵐ[volume] _
    rw [ContinuousLinearMap.star_eq_adjoint, show B = op kb from rfl, op_adjoint]
    filter_upwards [op_coe ka (op (tr_data kb) f)] with x hx
    rw [hx, action_congr _ (op_coe (tr_data kb) f)]
    simp only [action, htr]
    exact cross_comp hg hg' hC dec dec' ht hD hd ap hb hf x
  have h := cross_operator_bound hg hg' hC dec dec' ht hD hd hh ha hb (Lp.memLp f)
  have hE : E (⇑(T f)) ≤ ENNReal.ofReal R ^ 2 * E (⇑f) := by
    refine (lintegral_congr_ae (hA.mono fun x hx => congrArg
      (fun z => ‖z‖ₑ ^ 2) hx)).le.trans (h.trans_eq ?_)
    rw [show ENNReal.ofReal R = _ from ENNReal.ofReal_mul
      (by positivity : 0 ≤ 320 * C ^ 2 * (D + H) ^ 2 * (a / b)), ENNReal.ofReal_pow mass_nn]
  rw [← lp_square (Lp.memLp (T f)).aestronglyMeasurable,
    ← lp_square (Lp.memLp f).aestronglyMeasurable, ← mul_pow] at hE
  have he := (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ)<2)).mp
    (by simpa only [ENNReal.rpow_two] using hE)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne) he
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal R0] using hr

private theorem sum_geo_row (s : Finset ℕ) (i : ℕ) :
    ∑ j : s, (3 / 4 : ℝ) ^ ((j.val : ℤ) - (i : ℤ)).natAbs ≤ 7 := by
  let z (k : ℤ) := (3 / 4 : ℝ) ^ k.natAbs
  have hn : HasSum (fun k : ℕ => (3 / 4 : ℝ) ^ k) 4 := by
    convert hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ)) (by norm_num) using
      1; norm_num
  have hn' := hn.mul_left (3 / 4 : ℝ)
  have hZ : HasSum z 7 := by
    convert hn.int_rec hn' using 1
    · funext k; cases k with
      | ofNat n => rfl
      | negSucc n => simp [z, pow_succ']
    · norm_num
  let e (j : s) : ℤ := (j.val : ℤ) - i
  have he : Function.Injective e := fun j l h => Subtype.ext (by dsimp [e] at h; omega)
  change (∑ j, z (e j)) ≤ 7
  rw [← Finset.sum_image (f := z) (s := Finset.univ) he.injOn, ← hZ.tsum_eq]
  exact hZ.summable.sum_le_tsum _ (fun j _ => pow_nonneg (by norm_num) _)

private theorem finite_analysis_bound (s : Finset ℕ) (A : ℕ → Ltwo →L[ℂ] Ltwo)
    {T : ℝ} (hT : 0 ≤ T) (ha : ∀ i, ‖A i‖ ≤ T)
    (hab : ∀ i j : ℕ, i ≤ j → ‖A i * star (A j)‖ ≤ T ^ 2 * (1 / 2 : ℝ) ^ (j - i)) (f : Ltwo) :
    ∑ j ∈ s, ‖A j f‖ ^ 2 ≤ 7 * T ^ 2 * ‖f‖ ^ 2 := by
  classical
  rcases subsingleton_or_nontrivial Ltwo with th | nh
  · let trivialSpace : Subsingleton Ltwo := th
    simp [Subsingleton.elim f 0]
  let nontrivialSpace : Nontrivial Ltwo := nh
  rcases hT.eq_or_lt with h|hp
  · have h0 (i : ℕ) : A i = 0 := norm_le_zero_iff.mp (by simpa only [← h] using ha i)
    simp [h0, ← h]
  let Q (i : s) := star (A i.val) * A i.val
  let d (i j : s) := ((j.val : ℤ) - (i.val : ℤ)).natAbs
  let b (i j : s) := T ^ 2 * (3 / 4 : ℝ) ^ (d i j)
  have hpair (i j : s) : ‖A i.val * star (A j.val)‖ ≤ T ^ 2 * (1 / 2 : ℝ) ^ (d i j) := by
    rcases le_total i.val j.val with h|h
    · have hd : d i j = j.val - i.val := by dsimp [d]; omega
      rw [hd]; exact hab _ _ h
    · have hd : d i j = i.val - j.val := by dsimp [d]; omega
      rw [hd, ← norm_star, star_mul, star_star]
      exact hab _ _ h
  have starA (i : ℕ) : ‖star (A i)‖ = ‖A i‖ := ContinuousLinearMap.adjoint.norm_map (A i)
  have hQQ (i j : s) : ‖Q i * Q j‖ ≤ b i j ^ 2 := by
    change ‖(star (A i.val) * A i.val) * (star (A j.val) * A j.val)‖ ≤ _
    rw [show (star (A i.val) * A i.val) * (star (A j.val) * A j.val) = star (A i.val) *
      (A i.val * star (A j.val)) * A j.val by simp only [mul_assoc]]
    calc _ ≤ (‖star (A i.val)‖ * ‖A i.val * star (A j.val)‖) * ‖A j.val‖ :=
             (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
         _ ≤ (T * (T ^ 2 * ((3 / 4 : ℝ) ^ 2) ^ (d i j))) * T := by
             rw [starA]
             have hm := (hpair i j).trans (mul_le_mul_of_nonneg_left
               (pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ))
                 (by norm_num : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2) (d i j)) (sq_nonneg _))
             exact mul_le_mul (mul_le_mul (ha _) hm (norm_nonneg _) hT) (ha _) (by positivity)
               (by positivity)
         _ = _ := by dsimp [b]; rw [← pow_mul, mul_comm 2 (d i j), pow_mul]; ring
  have hQ i : ‖Q i‖ ≤ T ^ 2 := by
    apply (norm_mul_le _ _).trans
    rw [starA, sq]; gcongr <;> apply ha
  have hsum := ScatteringCotlar.cotlar_selfadjoint Q b (fun i => IsSelfAdjoint.star_mul_self _)
    (M := T ^ 2) (B := 7 * T ^ 2) (sq_nonneg _) (by positivity)
      (by intros; dsimp [b]; positivity) hQ hQQ (fun i => by
      dsimp [b]; rw [← Finset.mul_sum, mul_comm (7 : ℝ)]; exact mul_le_mul_of_nonneg_left
        (sum_geo_row s i.val) (sq_nonneg _))
  have hid : (↑(∑ i : s, ‖A i.val f‖ ^ 2) : ℂ) = ⟪((∑ i, Q i) f), f⟫_ℂ := by
    rw [sum_apply, sum_inner, Complex.ofReal_sum]
    apply Finset.sum_congr rfl fun i _ => ?_
    simp only [Q, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have he := congrArg norm hid
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at he
  rw [← Finset.sum_attach s (fun i => ‖A i f‖ ^ 2)]
  change (∑ i : s, ‖A i.val f‖ ^ 2) ≤ _
  rw [he]
  calc _ ≤ ‖(∑ i, Q i) f‖ * ‖f‖ := norm_inner_le_norm _ _
       _ ≤ (7 * T ^ 2 * ‖f‖) * ‖f‖ := by
         gcongr; exact ((∑ i, Q i).le_opNorm f).trans (mul_le_mul_of_nonneg_right hsum
           (norm_nonneg _))
       _ = _ := by ring

private theorem fine_frozen_energy {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3)
    {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) {D H : ℝ} (hD : D ≤ 1 / 2)
    (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∑' j : ℕ, E (action (frozen g τ ((2 : ℝ) ^ j)) f) ≤
      ENNReal.ofReal (7 * (20 * C * mass * (D + H)) ^ 2) * E f := by
  let data (j : ℕ) := frozenData hg hC dec ht hD hd (pow_pos two_pos j)
  let A (j : ℕ) := op (data j)
  let T := 20 * C * mass * (D + H)
  have d0 := (abs_nonneg _).trans (hd 0)
  have h0 := (abs_nonneg _).trans (hh 0)
  have m0 := mass_nn
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA (i : ℕ) : ‖A i‖ ≤ T := by
    apply (op_norm _).trans
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [T]; nlinarith [mul_nonneg (mul_nonneg hC m0) d0, mul_nonneg (mul_nonneg hC m0) h0]
  have hcross (i j : ℕ) (hij : i ≤ j) : ‖A i * star (A j)‖ ≤ T ^ 2 * (1 / 2 : ℝ) ^ (j - i) := by
    apply (cross_mul_adjoint hg hC dec ht hD hd hh (one_le_pow₀ one_le_two)
      (pow_pos two_pos j)).trans
    have hs : (2 : ℝ) ^ i / 2 ^ j = (1 / 2 : ℝ) ^ (j - i) := by
      rw [one_div, inv_pow, pow_sub₀ _ two_ne_zero hij]; field_simp
    rw [hs]; dsimp [T]
    have hh' : 0 ≤ C ^ 2 * (D + H) ^ 2 * (1 / 2 : ℝ) ^ (j - i) * mass ^ 2 := by positivity
    nlinarith only [hh']
  rw [tsum_eq_iSup_sum]
  apply iSup_le fun s => ?_
  let F := hf.toLp f
  have h := finite_analysis_bound s A hT hA hcross F
  have e (j : ℕ) : E (action (frozen g τ (2 ^ j)) f) = ENNReal.ofReal (‖A j F‖ ^ 2) := by
    have hae := op_coe (data j) F
    rw [action_congr _ hf.coeFn_toLp] at hae
    rw [show E (action (frozen g τ (2 ^ j)) f) = E (⇑(A j F)) from lintegral_congr_ae
      (hae.symm.mono fun x hx => congrArg (fun z => ‖z‖ₑ ^ 2) hx)]
    rw [← lp_square (Lp.memLp _).aestronglyMeasurable, ← Lp.eNorm_def, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), ← lp_square hf.aestronglyMeasurable,
    ← Lp.eNorm_toLp hf, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end DyadicDeformation

end

section

open Set Filter
open scoped ENNReal NNReal
open MathlibExt.Analysis.Wavelet.ScatteringCascade

-- Move the deformation one layer at a time; each step costs the energy reaching that depth.
namespace DeformationCascade

private theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

private theorem half_le {x y : ℝ≥0∞} : x ^ (1 / 2 : ℝ) ≤ y ↔ x ≤ y ^ 2 := by
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : 0 < (2 : ℝ)), ENNReal.rpow_two]

private noncomputable abbrev twoNorm {ι : Type*} (v : ι → ℝ≥0∞) := (∑' i, v i ^ 2) ^ (1 / 2 : ℝ)

private theorem twoNorm_triangle {ι : Type*} (u v w : ι → ℝ≥0∞) (h : ∀ i, u i ≤ v i + w i) :
    twoNorm u ≤ twoNorm v + twoNorm w := by
  apply half_le.mpr
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => half_le.mp ?_
  calc (∑ i ∈ s, u i ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ i ∈ s, (v i + w i) ^ 2) ^ (1 / 2 : ℝ) := by
         gcongr with i _; exact h i
       _ ≤ (∑ i ∈ s, v i ^ 2) ^ (1 / 2 : ℝ) + (∑ i ∈ s, w i ^ 2) ^ (1 / 2 : ℝ) := by
             simpa only [ENNReal.rpow_two] using ENNReal.Lp_add_le s v w (by norm_num : 1 ≤ (2 : ℝ))
       _ ≤ _ := add_le_add (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num : 0 ≤ (1 / 2 : ℝ)))
             (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num : 0 ≤ (1 / 2 : ℝ)))

private abbrev Paths (Λ : Type*) := Σ m, Fin m → Λ

private theorem split_paths {Λ : Type*} (w : Paths Λ → ℝ≥0∞) :
    (∑' p, w p) = w ⟨0, Fin.elim0⟩ + ∑' i, ∑' p : Paths Λ, w ⟨p.1 + 1, Fin.cons i p.2⟩ := by
  rw [tsum_sigma', tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · simp [tsum_fintype, Subsingleton.elim (default : Fin 0 → Λ) Fin.elim0]
  · simp_rw [tsum_paths_succ, tsum_sigma' (fun p : Paths Λ => _)]
    exact tsum_comm

variable {X Y Λ : Type*}

private def moved (A : X → Y) (U : Λ → X → X) (L : X → X) :
    (n : ℕ) → {m : ℕ} → (Fin m → Λ) → X → Y
  | 0, _, p, x => A (propagator U p (L x))
  | _ + 1, 0, _, x => A x
  | n + 1, _ + 1, p, x => moved A U L n (Fin.tail p) (U (p 0) x)

private theorem moved_cons (A : X → Y) (U : Λ → X → X) (L : X → X) (n : ℕ) {m : ℕ}
    (i : Λ) (p : Fin m → Λ) (x : X) :
    moved A U L (n + 1) (Fin.cons i p) x = moved A U L n p (U i x) := by
      simp only [moved, Fin.tail_cons, Fin.cons_zero]

private theorem moved_far (A : X → Y) (U : Λ → X → X) (L : X → X) {n m : ℕ} (hm : m < n)
    (p : Fin m → Λ) (x : X) : moved A U L n p x = A (propagator U p x) := by
  induction m generalizing n x with
  | zero => cases n with | zero => omega | succ n => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (by omega) (Fin.tail p) (U (p 0) x)

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

private theorem step_energy (A : X → Y) (U : Λ → X → X) (L : X → X) (e : X → ℝ≥0∞) (B : ℝ≥0∞)
    (hl : ∀ x y, edist (A x) (A y) ^ 2 + ∑' i, edist (U i x) (U i y) ^ 2 ≤ edist x y ^ 2)
    (hd : ∀ x, edist (A (L x)) (A x) ^ 2 + ∑' i, edist (U i (L x)) (L (U i x)) ^ 2 ≤ B ^ 2 * e x)
    (n : ℕ) (x : X) :
    (∑' p : Paths Λ, edist (moved A U L n p.2 x) (moved A U L (n + 1) p.2 x) ^ 2) ≤
      B ^ 2 * ∑' p : Fin n → Λ, e (propagator U p x) := by
  induction n generalizing x with
  | zero =>
    rw [split_paths]; simp only [propagator_zero, id_eq, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_nsmul]
    change edist (A (L x)) (A x) ^ 2 + _ ≤ B ^ 2 * e x
    refine le_trans (add_le_add_right (tsum_le_tsum fun i => ?_) _) (hd x)
    simpa only [moved_cons, moved, propagator_cons, Fin.tail_cons,
      Fin.cons_zero] using tsum_edist_sq_le A U hl (U i (L x)) (L (U i x))
  | succ n ih =>
    rw [split_paths, tsum_paths_succ]
    simp only [propagator_cons, moved, edist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i => ih (U i x)

private theorem stability (A : X → Y) (U : Λ → X → X) (L : X → X) (e : X → ℝ≥0∞) (B : ℝ≥0∞)
    (hl : ∀ x y, edist (A x) (A y) ^ 2 + ∑' i, edist (U i x) (U i y) ^ 2 ≤ edist x y ^ 2)
    (hd : ∀ x, edist (A (L x)) (A x) ^ 2 + ∑' i, edist (U i (L x)) (L (U i x)) ^ 2 ≤ B ^ 2 * e x)
    (x : X) :
    (∑' p : Paths Λ, edist (A (propagator U p.2 (L x))) (A (propagator U p.2 x)) ^ 2) ^
      (1 / 2 : ℝ) ≤
      B * ∑' m : ℕ, (∑' p : Fin m → Λ, e (propagator U p x)) ^ (1 / 2 : ℝ) := by
  let d (n k : ℕ) (p : Paths Λ) := edist (moved A U L n p.2 x) (moved A U L k p.2 x)
  let v (m : ℕ) := (∑' p : Fin m → Λ, e (propagator U p x)) ^ (1 / 2 : ℝ)
  have hstep (n : ℕ) : twoNorm (d n (n + 1)) ≤ B * v n := by
    apply half_le.mpr
    rw [mul_pow, show (v n) ^ 2 = _ from half_sq _]
    exact step_energy A U L e B hl hd n x
  have hN (n : ℕ) : twoNorm (d 0 n) ≤ B * ∑ i ∈ Finset.range n, v i := by
    induction n with
    | zero => simp [d, twoNorm]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      exact (twoNorm_triangle _ _ _ (fun p => edist_triangle _ (moved A U L n p.2 x) _)).trans
        (add_le_add ih (hstep n))
  apply half_le.mpr
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let N := s.sup Sigma.fst + 1
  calc _ = ∑ p ∈ s, (d 0 N p) ^ 2 := by
             apply Finset.sum_congr rfl fun p hp => ?_
             dsimp only [d]
             rw [moved_far A U L (show p.1 < N from Nat.lt_succ_of_le (Finset.le_sup hp))]
             rfl
       _ ≤ ∑' p, (d 0 N p) ^ 2 := sum_le_tsum s
       _ ≤ _ := half_le.mp ((hN N).trans (mul_le_mul_right (sum_le_tsum (Finset.range N)) B))

end DeformationCascade

end

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Wavelet.Scattering1D

-- Combine the square-summable fine-scale estimates with the finitely many negative scales for fixed
-- J.
namespace DeformationLayer
open KernelOperator FineRemainder DyadicDeformation DeformationEstimates
open DeformationCascade

private theorem warp_mem {τ : ℝ → ℝ} (ht : ContDiff ℝ 2 τ) (hd : ∀ x, |deriv τ x| ≤ 1 / 2)
    (hb : ∃ M, ∀ x, |τ x| ≤ M) {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp (f ∘ warp τ) 2 volume :=
  (hf.of_measure_le_smul (by simp) (warp_map_le ht hd hb)).comp_of_map
    (continuous_id.sub ht.continuous).aemeasurable

private noncomputable abbrev err (g : ℝ → ℂ) (τ : ℝ → ℝ) (f : ℝ → ℂ) (j : ℤ) :=
  E (modulusLayer g j (f ∘ warp τ) - (modulusLayer g j f) ∘ warp τ)

private theorem integrable_rem {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3) {τ : ℝ → ℝ}
      (ht : ContDiff ℝ 2 τ)
    {D H : ℝ} (hD : D ≤ 1 / 2) (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (x : ℝ) : Integrable
      (fun u => f u * remainder g τ a x u) := by
  let w (u : ℝ) := envelope (a * (x - u))
  have hi : Integrable w := (envelope_int.comp_mul_left' ha.ne').comp_sub_left x
  have h2 : MemLp w 2 volume := by
    refine (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr (hi.mono'
      (hi.aestronglyMeasurable.pow 2) (.of_forall fun u => ?_))
    have hp : 0 ≤ w u := by dsimp [w, envelope]; positivity
    have hw : w u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [abs_nonneg (a * (x - u))]) (by norm_num)
    simpa [Real.norm_eq_abs, abs_of_nonneg hp, sq] using mul_le_of_le_one_right hp hw
  have hr : MemLp (remainder g τ a x) 2 volume := by
    apply h2.of_le_mul (c := a * (16 * C * (H + 2 * D) / Real.sqrt a))
    · unfold remainder
      have h1 := hg.continuous.measurable
      have h2' := ht.continuous.measurable
      have h3 := (ht.continuous_deriv (by norm_num)).measurable
      fun_prop
    · refine .of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [w, envelope]; positivity)]
      exact fine_kernel_bound (hg.differentiable (by norm_num)) hC
        (fun t => by simpa using dec 1 (by decide) t) ht hD hd hh ha x u
  exact hf.integrable_mul hr

private theorem fine_split {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3) {τ : ℝ → ℝ}
      (ht : ContDiff ℝ 2 τ)
    {D H : ℝ} (hD : D ≤ 1 / 2) (hd : ∀ u, |deriv τ u| ≤ D) (hh : ∀ u, |iteratedDeriv 2 τ u| ≤ H)
    (hb : ∃ M, ∀ x, |τ x| ≤ M) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (n : ℕ) :
    let w := f ∘ warp τ
    let a := (2 : ℝ) ^ n
    err g τ f n ≤ 2 * E (action (frozen g τ a) w) + 2 * E (Rop g τ a w) := by
  let a := (2 : ℝ) ^ n
  let w := f ∘ warp τ
  let k := dilate g n
  have ha : 0 < a := pow_pos two_pos n
  have hhf u := (hd u).trans hD
  have hw : MemLp w 2 volume := warp_mem ht hhf hb hf
  have hk : MemLp k 2 volume := ConcreteLayer.scaled_memLp hg.continuous (C :=
    C) (fun t => by simpa using dec 0 (by decide) t) _
  have hdata := frozenData hg hC dec ht hD hd ha
  let A := action (frozen g τ a) w
  let R := Rop g τ a w
  have splitAt (x) : (w ⋆[mult] k) x - (f ⋆[mult] k) (warp τ x) = A x + R x := by
    rw [warp_convolution_diff ht hhf hb hf hk]
    change _ = (∫ u, frozen g τ a x u * w u) + (∫ u, w u * remainder g τ a x u)
    have hi : Integrable (fun u => frozen g τ a x u * w u) := (row_mem hdata x).integrable_mul hw
    rw [← integral_add hi (integrable_rem hg hC dec ht hD hd hh ha hw x)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [a, w, k, warp, frozen, profile, remainder, dilate, zpow_natCast, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one, Function.comp_apply]
    rw [mul_assoc ((2 : ℝ) ^ n) (1 - deriv τ u) (x - u)]
    ring_nf
  have hpt (x : ℝ) : ‖modulusLayer g n w x - modulusLayer g n f (warp τ x)‖ₑ ^ 2 ≤ 2 * ‖A x‖ₑ ^ 2 +
    2 * ‖R x‖ₑ ^ 2 := by
    have hr : ‖modulusLayer g n w x - modulusLayer g n f (warp τ x)‖ ≤ ‖A x + R x‖ := by
      rw [← splitAt]; simpa only [modulusLayer, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] using abs_norm_sub_norm_le ((w ⋆[mult] k) x) ((f ⋆[mult] k) (warp τ x))
    have h := pow_le_pow_left₀ (norm_nonneg _) (hr.trans (norm_add_le _ _)) 2
    have hh' : ‖modulusLayer g n w x - modulusLayer g n f (warp τ x)‖ ^ 2 ≤ 2 * ‖A x‖ ^ 2 + 2 *
      ‖R x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A x‖ - ‖R x‖)]
    simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_ofNat, ofReal_norm] using ENNReal.ofReal_le_ofReal hh'
  apply (lintegral_mono hpt).trans_eq
  have hmeas : Measurable (fun x => (2 : ℝ≥0∞) * ‖A x‖ₑ ^ 2) :=
    measurable_const.mul ((action_meas hdata hw.aestronglyMeasurable).eNorm.pow_const 2)
  rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp)]

private theorem fine_energy {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {C : ℝ} (hC : 0 ≤ C)
    (dec : ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n g t‖ ≤ C / (1 + |t|) ^ 3) :
    ∃ M : ℝ≥0, ∀ τ : ℝ → ℝ, ContDiff ℝ 2 τ → (∃ m, ∀ x, |τ x| ≤ m) → ∀ D H : ℝ, D ≤ 1 / 2 →
      (∀ u, |deriv τ u| ≤ D) → (∀ u, |iteratedDeriv 2 τ u| ≤ H) → ∀ f : ℝ → ℂ, MemLp f 2 volume →
      (∑' n : ℕ, err g τ f n) ≤ M * ENNReal.ofReal (D + H) ^ 2 * E f := by
  let F := ENNReal.ofReal (20 * C * mass)
  let R := ENNReal.ofReal (32 * C * (∫ u, envelope u))
  let M := 4 * (7 * F ^ 2 + 2 * R ^ 2)
  have hM : M ≠ ∞ := by dsimp [M, F, R]; finiteness
  refine ⟨M.toNNReal, ?_⟩
  intro τ ht hb D H hD hd hh f hf
  have d0 := (abs_nonneg _).trans (hd 0)
  have h0 := (abs_nonneg _).trans (hh 0)
  have m0 := mass_nn
  have r0 : 0 ≤ ∫ u, envelope u := integral_nonneg (fun u => by dsimp [envelope]; positivity)
  let S := ENNReal.ofReal (D + H)
  let w := f ∘ warp τ
  have hw : MemLp w 2 volume := warp_mem ht (fun u => (hd u).trans hD) hb hf
  have hwE : E w ≤ 2 * E f := lintegral_warp_le ht (fun u => (hd u).trans hD) hb
    (fun x => ‖f x‖ₑ ^ 2)
  have hF := fine_frozen_energy hg hC dec ht hD hd hh hw
  have hR := fine_square_sum (hg.differentiable (by norm_num)) hC
    (fun t => by simpa using dec 1 (by decide) t) ht hD hd hh hw
  have hcf : ENNReal.ofReal (7 * (20 * C * mass * (D + H)) ^ 2) = 7 * (F * S) ^ 2 := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 20 * C * mass), ENNReal.ofReal_ofNat]
  have hcr : ENNReal.ofReal (16 * C * (H + 2 * D) * (∫ u, envelope u)) ≤ R * S := by
    rw [show R * S = ENNReal.ofReal ((32 * C * (∫ u,
      envelope u)) * (D + H)) from (ENNReal.ofReal_mul (by positivity)).symm]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (mul_nonneg hC h0) r0]
  refine (tsum_le_tsum (fine_split hg hC dec ht hD hd hh hb hf)).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.coe_toNNReal hM]
  rw [hcf] at hF
  calc _ ≤ 2 * (7 * (F * S) ^ 2 * E w) + 2 * (2 * E w * (R * S) ^ 2) :=
           add_le_add (mul_le_mul_right hF _) (mul_le_mul_right (hR.trans (mul_le_mul_right
           (pow_le_pow_left' hcr 2) _)) _)
       _ = (2 * (7 * F ^ 2 + 2 * R ^ 2) * S ^ 2) * E w := by ring
       _ ≤ _ := (mul_le_mul_right hwE _).trans_eq (by dsimp [S, M]; ring)

private theorem scale_cover (J : ℤ) (g : ℤ → ℝ≥0∞) :
    (∑' i : {j : ℤ // -J < j}, g i) ≤ (∑' n : ℕ, g n) + ∑ j ∈ Finset.Ioo (-J) 0, g j := by
  classical
  let s := Finset.Ioo (-J) 0
  let e (j : {j : ℤ // -J < j}) : ℕ ⊕ ↥s := if h : 0 ≤ j.val then .inl j.val.toNat else .inr ⟨j.val,
    Finset.mem_Ioo.mpr ⟨j.property, lt_of_not_ge h⟩⟩
  let v : ℕ ⊕ ↥s → ℤ := Sum.elim (fun n => (n : ℤ)) Subtype.val
  have hv (j) : v (e j) = j.val := by dsimp [e, v]; split <;> simp_all
  have he : Function.Injective e := fun i j h => Subtype.ext ((hv i).symm.trans
    ((congrArg v h).trans (hv j)))
  have h := tsum_comp_le_tsum_of_injective he (g ∘ v)
  rw [Summable.tsum_sum (f := g ∘ v) CompleteLattice.summable CompleteLattice.summable] at h
  simpa only [Function.comp_apply, hv, v, Sum.elim_inl, Sum.elim_inr, tsum_fintype (β := ↥s),
    Finset.sum_coe_sort, s] using h

private theorem all_layer_error {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ) :
    ∃ M : ℝ≥0, ∀ τ : ℝ → ℝ, ContDiff ℝ 2 τ → ∀ T D H : ℝ, D ≤ 1 / 2 →
      (∀ u, |τ u| ≤ T) → (∀ u, |deriv τ u| ≤ D) → (∀ u, |iteratedDeriv 2 τ u| ≤ H) →
      ∀ f : ℝ → ℂ, MemLp f 2 volume →
      E (((f ∘ warp τ) ⋆[mult] lowPass φ J) - (f ⋆[mult] lowPass φ J)) + (∑' j : {j : ℤ // -J < j},
        err ψ τ f j) ≤
        ((M : ℝ≥0∞) * ENNReal.ofReal (T + D + H)) ^ 2 * E f := by
  let k := lowPass φ J
  obtain ⟨hk, hk₂, hk'⟩ := lowPass_regular hw J
  obtain ⟨c, hc⟩ := modulus_commutator_one_scale hw
  obtain ⟨_, _, hg, hφ, ⟨C, hC⟩, _⟩ := hw
  have hC0 : 0 ≤ C := (norm_nonneg (ψ 0)).trans (by simpa using (hC 0 (by decide) 0).1)
  obtain ⟨cf, hfine⟩ := fine_energy hg hC0 (fun n hn t => (hC n hn t).1)
  have hki : Integrable k := ConcreteLayer.int_scaled hφ.continuous (C :=
    C) (fun t => by simpa using (hC 0 (by decide) t).2) (-J)
  let A := ∫⁻ t, ‖k t‖ₑ
  let B := ∫⁻ t, ‖deriv k t‖ₑ
  let q : ℝ≥0∞ := (Finset.Ioo (-J) 0).card
  let W := 2 * (A + 4 * B) ^ 2 + ((cf : ℝ≥0∞) + q * c ^ 2)
  have hA : A ≠ ∞ := hki.hasFiniteIntegral.ne
  have hB : B ≠ ∞ := hk'.hasFiniteIntegral.ne
  have hW : W ≠ ∞ := by dsimp only [W, q]; finiteness
  have hroot : W ^ (1 / 2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hW).ne
  refine ⟨(W ^ (1 / 2 : ℝ)).toNNReal, ?_⟩
  intro τ ht T D H hD hT hd hh f hf
  have t0 := (abs_nonneg _).trans (hT 0)
  have d0 := (abs_nonneg _).trans (hd 0)
  have h0 := (abs_nonneg _).trans (hh 0)
  let S := ENNReal.ofReal (T + D + H)
  have hds : ENNReal.ofReal D ≤ S := ENNReal.ofReal_le_ofReal (by linarith)
  have hts : ENNReal.ofReal T ≤ S := ENNReal.ofReal_le_ofReal (by linarith)
  have hsc : ∀ j, err ψ τ f j ≤ (c : ℝ≥0∞) ^ 2 * S ^ 2 * E f := by
    intro j
    have hh' := pow_le_pow_left' (hc j f hf τ ht ⟨T, hT⟩ D hD hd) 2
    simp only [half_sq, mul_pow] at hh'
    exact hh'.trans (by gcongr)
  have hfin := (hfine τ ht ⟨T, hT⟩ D H hD hd hh f hf).trans
    (show (cf : ℝ≥0∞) * ENNReal.ofReal (D + H) ^ 2 * E f ≤ cf * S ^ 2 *
      E f by gcongr; dsimp [S]; gcongr; linarith)
  have hs : ∑' j : {j : ℤ // -J < j}, err ψ τ f j ≤ ((cf : ℝ≥0∞) + q * c ^ 2) * S ^ 2 * E f := by
    apply (scale_cover J (err ψ τ f)).trans
    have hneg := Finset.sum_le_sum (s := Finset.Ioo (-J) 0) (fun j _ => hsc j)
    rw [Finset.sum_const, nsmul_eq_mul] at hneg
    exact (add_le_add hfin hneg).trans_eq (by dsimp only [q]; ring)
  have hlow := pow_le_pow_left' (input_deformation_bound ht hT hd hD hk hk₂ hf) 2
  simp only [mul_pow, half_sq] at hlow
  have hcoef : ENNReal.ofReal D * A + 2 * (ENNReal.ofReal (T + T) * B) ≤ (A + 4 * B) * S := by
    rw [ENNReal.ofReal_add t0 t0, ← two_mul]
    calc _ ≤ S * A + 2 * (2 * S * B) := by gcongr
         _ = _ := by ring
  rw [ENNReal.coe_toNNReal hroot, mul_pow, half_sq]
  apply (add_le_add (hlow.trans (mul_le_mul_right (pow_le_pow_left' hcoef 2) _)) hs).trans_eq
  change 2 * E f * ((A + 4 * B) * S) ^ 2 + _ = W * S ^ 2 * E f
  dsimp only [W]; ring

end DeformationLayer

end

section

open MeasureTheory
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Wavelet.Scattering1D MathlibExt.Analysis.Wavelet.ScatteringCascade
open KernelOperator DeformationEstimates DeformationLayer

private structure RealSignal where
  val : ℝ → ℂ
  mem : MemLp val 2 volume
  real_val : ∀ x, (val x).im = 0

private noncomputable def RealSignal.asLp (x : RealSignal) : Ltwo := x.mem.toLp x.val

private noncomputable instance instPseudoEMetricSpaceRealSignal : PseudoEMetricSpace RealSignal :=
  PseudoEMetricSpace.induced RealSignal.asLp inferInstance

private theorem packed_edist_sq {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    edist (hf.toLp f) (hg.toLp g) ^ 2 = E (f - g) := by
  rw [eDist_eq_eNorm_sub, ← hf.toLp_sub hg, Lp.eNorm_toLp,
    lp_square (hf.sub hg).aestronglyMeasurable]

private theorem signal_edist_sq (x y : RealSignal) : edist x y ^ 2 = E (x.val - y.val) :=
    packed_edist_sq x.mem y.mem

private theorem concrete_stability {ψ φ : ℝ → ℂ} (hw : IsScatteringWavelet ψ φ) (J : ℤ) :
    ∃ M : ℝ≥0, ∀ f : ℝ → ℂ, MemLp f 2 volume → (∀ x, (f x).im = 0) → ∀ τ : ℝ → ℝ,
    ContDiff ℝ 2 τ → ∀ T D H : ℝ, D ≤ 1 / 2 → (∀ x, |τ x| ≤ T) → (∀ x, |deriv τ x| ≤ D) →
    (∀ x, |iteratedDeriv 2 τ x| ≤ H) →
    (∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
      E (windowedScattering ψ φ J p.2 (f ∘ warp τ) - windowedScattering ψ φ J p.2 f)) ^
      (1 / 2 : ℝ) ≤
    ((M : ℝ≥0∞) * ENNReal.ofReal (T + D + H)) * ∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
      E (propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f)) ^ (1 / 2 : ℝ) := by
  obtain ⟨M, hM⟩ := all_layer_error hw J
  refine ⟨M, ?_⟩
  intro f hf hr τ ht T D H hD hT hd hh
  have hw' := hw
  obtain ⟨_, _, hψ, hφ, ⟨C, hC⟩, _⟩ := hw'
  let Λ := {j : ℤ // -J < j}
  let u (j : Λ) := modulusLayer ψ j
  let a := fun f : ℝ → ℂ => f ⋆[mult] lowPass φ J
  have hu (j : Λ) (x : RealSignal) : MemLp (u j x.val) 2 volume := by
    apply (ConcreteLayer.conv_memLp x.mem (ConcreteLayer.int_scaled hψ.continuous (C := C)
      (fun t => by simpa using (hC 0 (by decide) t).1) j.val)).norm.ofReal
  have ha (x : RealSignal) : MemLp (a x.val) 2 volume := ConcreteLayer.conv_memLp x.mem
    (ConcreteLayer.int_scaled hφ.continuous (C :=
      C) (fun t => by simpa using (hC 0 (by decide) t).2) (-J))
  let U (j : Λ) (x : RealSignal) : RealSignal := ⟨u j x.val, hu j x, fun _ => rfl⟩
  let A (x : RealSignal) : Ltwo := (ha x).toLp (a x.val)
  let L (x : RealSignal) : RealSignal := ⟨x.val ∘ warp τ, warp_mem ht (fun t => (hd t).trans hD) ⟨T,
    hT⟩ x.mem, fun t => x.real_val _⟩
  let e (x : RealSignal) := E x.val
  have hp {n : ℕ} (p : Fin n → Λ) (x : RealSignal) : (propagator U p x).val =
    propagator u p x.val := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (Fin.tail p) (U (p 0) x)
  have hA (x y : RealSignal) : edist (A x) (A y) ^ 2 = E (a x.val - a y.val) :=
    packed_edist_sq (ha x) (ha y)
  have hl (x y) : edist (A x) (A y) ^ 2 + ∑' i, edist (U i x) (U i y) ^ 2 ≤ edist x y ^ 2 := by
    simp only [hA, signal_edist_sq]
    exact ConcreteLayer.concrete_layer_contraction hw J x.mem y.mem
      (fun t => by simp [x.real_val, y.real_val])
  have hL (x) : edist (A (L x)) (A x) ^ 2 + ∑' i, edist (U i (L x)) (L (U i x)) ^ 2 ≤
      ((M : ℝ≥0∞) * ENNReal.ofReal (T + D + H)) ^ 2 * e x := by
    simp only [hA, signal_edist_sq]
    exact hM τ ht T D H hD hT hd hh x.val x.mem
  let x : RealSignal := ⟨f, hf, hr⟩
  have hs := DeformationCascade.stability A U L e _ hl hL x
  simp only [hA, e, hp] at hs
  exact hs

private theorem sup_norm_spec {v : ℝ → ℝ} (h : ∃ M, ∀ x, |v x| ≤ M) : ∀ x, |v x| ≤ ⨆ y, |v y| := by
  obtain ⟨M, hM⟩ := h
  exact le_ciSup ⟨M, fun y ⟨x, hx⟩ => hx ▸ hM x⟩

public section

/-- **Lipschitz continuity of the windowed scattering transform to deformations** (S. Mallat,
*Group invariant scattering*, Comm. Pure Appl. Math. 65 (2012), Theorem 2.12, equations
(49)–(50), in dimension `d = 1` for real-valued signals). Let `ψ` be an admissible scattering
wavelet and `J ∈ ℤ`. There is `C` such that for every real-valued `f ∈ L²(ℝ)` with
`‖U[P_J] f‖₁ = ∑_m (∑_{|p| = m} ‖U[p] f‖²)^{1/2} < ∞` and every `C²` displacement `τ` with
`‖τ'‖∞ ≤ 1/2`,
`‖S_J[P_J] L_τ f - S_J[P_J] f‖ ≤ C ‖U[P_J] f‖₁ K(τ)`, where `L_τ f(x) = f(x - τ(x))` and
`K(τ) = 2^{-J} ‖τ‖∞ + ‖τ'‖∞ max(log (‖Δτ‖∞ / ‖τ'‖∞), 1) + ‖τ''‖∞`, with
`‖Δτ‖∞ = sup_{x, u} |τ(x) - τ(u)|`.

The bound is vacuous when `τ` or `τ''` is unbounded (then `K(τ) = ∞` in the paper); the
statement assumes both bounded so that the suprema are finite. The paper's constant is in fact
uniform in `J` (its proof uses Lemmas 2.11 and 2.14, whose constants do not depend on `J`); the
statement records the weaker form with `C` chosen after `J`. -/
theorem windowedScattering_lipschitz_deformation
    {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, MemLp f 2 volume → (∀ x, (f x).im = 0) →
      (∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
          ∫⁻ x, ‖propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f x‖ₑ ^ 2) ^
            (1 / 2 : ℝ)) < ∞ →
      ∀ τ : ℝ → ℝ, ContDiff ℝ 2 τ → (∀ x, |deriv τ x| ≤ 1 / 2) →
        (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |iteratedDeriv 2 τ x| ≤ M) →
        (∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
            ∫⁻ x, ‖windowedScattering ψ φ J p.2 (fun y => f (y - τ y)) x -
              windowedScattering ψ φ J p.2 f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          C * (∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
              ∫⁻ x, ‖propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f x‖ₑ ^ 2) ^
                (1 / 2 : ℝ)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-J) * (⨆ x, |τ x|) +
              (⨆ x, |deriv τ x|) *
                max (Real.log ((⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|) / ⨆ x, |deriv τ x|)) 1 +
              ⨆ x, |iteratedDeriv 2 τ x|) := by
  obtain ⟨M, hM⟩ := concrete_stability hψ.1 J
  let b := 1 + (2 : ℝ) ^ J
  have hb : 1 ≤ b := le_add_of_nonneg_right (zpow_pos (two_pos : (0 : ℝ) < 2) J).le
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  refine ⟨M * b.toNNReal, ?_⟩
  intro f hf hr hfin τ ht hd hτ hh
  let T := ⨆ x, |τ x|
  let D := ⨆ x, |deriv τ x|
  let H := ⨆ x, |iteratedDeriv 2 τ x|
  let K := (2 : ℝ) ^ (-J) * T + D * max (Real.log ((⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|) / D)) 1 + H
  let S := ∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
    E (propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f)) ^ (1 / 2 : ℝ)
  have hT := sup_norm_spec hτ
  have hD := sup_norm_spec (v := deriv τ) ⟨1 / 2, hd⟩
  have hH := sup_norm_spec hh
  have t0 : 0 ≤ T := (abs_nonneg (τ 0)).trans (hT 0)
  have d0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have h0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hreal : T + D + H ≤ b * K := by
    have hl : (2 : ℝ) ^ (-J) * T + D + H ≤ K := by
      dsimp only [K]; gcongr; exact le_mul_of_one_le_right d0 (le_max_right _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hl hb0)
    have hpow : b * (2 : ℝ) ^ (-J) = (2 : ℝ) ^ (-J) + 1 := by
      dsimp [b]; rw [add_mul, one_mul, zpow_neg, mul_inv_cancel₀ (zpow_pos two_pos J).ne']
    rw [mul_add, mul_add, ← mul_assoc, hpow, add_mul, one_mul]
    linarith [le_mul_of_one_le_left d0 hb, le_mul_of_one_le_left h0 hb,
      mul_nonneg (zpow_pos two_pos (-J)).le t0]
  have hs := hM f hf hr τ ht T D H (ciSup_le hd) hT hD hH
  change _ ≤ ((M * b.toNNReal : ℝ≥0) : ℝ≥0∞) * S * ENNReal.ofReal K
  change S < ∞ at hfin
  calc _ ≤ ((M : ℝ≥0∞) * ENNReal.ofReal (T + D + H)) * ((S.toNNReal : ℝ≥0∞)) := by
         rw [ENNReal.coe_toNNReal hfin.ne]; exact hs
       _ ≤ _ := by
         rw [ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_mul]
         have he := ENNReal.ofReal_le_ofReal hreal
         rw [ENNReal.ofReal_mul hb0] at he
         calc _ ≤ ((M : ℝ≥0∞) * (ENNReal.ofReal b * ENNReal.ofReal K)) * S := by gcongr
              _ = _ := by change _ = (M * ENNReal.ofReal b : ℝ≥0∞) * S * ENNReal.ofReal K; ring

end

end

end MathlibExt.Analysis.Wavelet.ScatteringWanted
