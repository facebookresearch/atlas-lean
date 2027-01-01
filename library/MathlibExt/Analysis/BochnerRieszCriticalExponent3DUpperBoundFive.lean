/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.BochnerRieszCriticalExponent3DDefs
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.SuccPred.IntervalSucc
import MathlibExt.Analysis.Fourier.HausdorffYoungSchwartz
import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.MajorArcIntegral
import MathlibExt.MeasureTheory.Integral.YoungConvolution

@[expose] public section

/-!
# The upper bound five for the 3D critical Bochner--Riesz exponent

This file proves `C77 ≤ 5`, where `C77` is the infimum of the admissible thresholds for the
Bochner--Riesz multipliers on `ℝ³`. The definitions are in
`MathlibExt.Analysis.BochnerRieszCriticalExponent3DDefs`.

Source: `optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, SHA-256
`4d3b9040c85617f26f07d0b08b68a1d82afc5c936922328f166a6282c72bcf55`.

Mathlib's Fourier pair uses `exp (2 * π * I * ·)`, with a negative sign in
the forward transform and a positive sign in the inverse. The operator `bochnerRiesz`
uses that paired normalization. It is dilation-equivalent to the source's
displayed `exp (I * x · ξ)` convention, so the `Lᵖ` boundedness range and
critical exponent are unchanged.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

/-- Tomas's classical `TT*` upper row. -/
def historicalUpperBoundFive : Prop :=
  C77 ≤ 5

open Set Filter Complex
open scoped FourierTransform RealInnerProductSpace Topology Convolution ComplexConjugate
open MetaMathlibExt.ColoredPartitionsJensen (tauL gL fourier_gL integrable_gL integrable_fourier_gL
  tauL_re tauL_mem_slitPlane norm_tauL_cpow norm_tauL_pos le_norm_tauL abs_le_norm_tauL
  continuous_tauL continuous_tauL_cpow)

-- In the comments and docstrings below, `λ` is the variable `lam` and `‖f‖_p` is
-- `eLpNorm f p volume`. Integrals of norms, of their squares and of functions with values in
-- `[0, ∞]` are lower Lebesgue integrals (`∫⁻`), and integrals of complex functions are Bochner
-- integrals (`∫`).

/-! ### Radial integrals on `ℝ³` in the squared norm -/

private lemma lintegral_sq_add_sq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p : ℝ × ℝ, φ (p.1 ^ 2 + p.2 ^ 2) =
      ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), φ t := by
  rw [← lintegral_comp_polarCoord_symm]
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      φ ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
        ENNReal.ofReal p.1 * φ (p.1 ^ 2) := by
    intro p _
    have h : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    simp only [polarCoord_symm_apply, smul_eq_mul, h]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet h1, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact pow_pos (mem_Ioi.1 hr) 2
    · intro ht
      exact ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt (le_of_lt ht)⟩
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun r ↦ r ^ 2) (f' := fun r ↦ 2 * r) measurableSet_Ioi
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun x hx y hy h ↦ (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 h) φ
  rw [himg] at h2
  rw [h2, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : (0 : ℝ) < r := hr
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [abs_of_pos (by positivity), mul_right_comm, ← mul_assoc,
    ← ENNReal.ofReal_mul hr'.le, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 2
  ring

private noncomputable def coord : R3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private lemma measurePreserving_coord : MeasurePreserving coord volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)))

-- For measurable `Φ : ℝ × ℝ → [0, ∞]`, the integral over `x ∈ ℝ³` of `Φ (x 0, ‖x‖ ^ 2)` is `π`
-- times the integral over `h ∈ ℝ` and `t > 0` of `Φ (h, h ^ 2 + t)`.
private lemma lintegral_coord_norm_sq {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x : R3, Φ (x 0, ‖x‖ ^ 2) =
      ENNReal.ofReal Real.pi * ∫⁻ h : ℝ, ∫⁻ t in Ioi (0 : ℝ), Φ (h, h ^ 2 + t) := by
  let G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦ Φ (p.1, p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))
  have hG : Measurable G := by fun_prop
  have h1 : ∀ x : R3, Φ (x 0, ‖x‖ ^ 2) = G (coord x) := by
    intro x
    have h2 : coord x = (x 0, x 1, x 2) := rfl
    simp only [G, h2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, add_assoc]
  simp_rw [h1]
  rw [measurePreserving_coord.lintegral_comp hG, Measure.volume_eq_prod,
    lintegral_prod _ hG.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr fun h ↦ lintegral_sq_add_sq (φ := fun t ↦ Φ (h, h ^ 2 + t)) (by fun_prop)

private lemma lintegral_comp_affine {F : ℝ → ℝ≥0∞} (hF : Measurable F) (c : ℝ) {a : ℝ}
    (ha : a ≠ 0) : ∫⁻ h : ℝ, F (c + a * h) = ENNReal.ofReal |a⁻¹| * ∫⁻ y, F y := by
  have h1 : ∫⁻ h : ℝ, F (c + a * h) = ∫⁻ y, F (c + y) ∂(Measure.map (a * ·) volume) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [h1, Real.map_volume_mul_left ha, lintegral_smul_measure, smul_eq_mul,
    lintegral_add_left_eq_self]

private lemma lintegral_bipolar_axis {F : ℝ → ℝ≥0∞} (hF : Measurable F) {s : ℝ}
    (hs : 1 / 2 ≤ s) :
    ∫⁻ η : R3, F (‖η‖ ^ 2) * F (‖EuclideanSpace.single 0 s - η‖ ^ 2) ≤
      ENNReal.ofReal Real.pi * (∫⁻ y, F y) ^ 2 := by
  have h1 : ∀ η : R3, F (‖η‖ ^ 2) * F (‖EuclideanSpace.single 0 s - η‖ ^ 2) =
      (fun p : ℝ × ℝ ↦ F p.2 * F ((s ^ 2 + p.2) + (-(2 * s)) * p.1)) (η 0, ‖η‖ ^ 2) := by
    intro η
    have : ‖EuclideanSpace.single 0 s - η‖ ^ 2 = (s ^ 2 + ‖η‖ ^ 2) + (-(2 * s)) * η 0 := by
      rw [norm_sub_sq_real]
      simp [EuclideanSpace.inner_single_left]
      ring
    simp only [this]
  simp_rw [h1]
  rw [lintegral_coord_norm_sq
    (Φ := fun p : ℝ × ℝ ↦ F p.2 * F ((s ^ 2 + p.2) + (-(2 * s)) * p.1)) (by fun_prop)]
  gcongr
  calc ∫⁻ h : ℝ, ∫⁻ t in Ioi (0 : ℝ), F (h ^ 2 + t) * F ((s ^ 2 + (h ^ 2 + t)) + (-(2 * s)) * h)
      ≤ ∫⁻ h : ℝ, ∫⁻ t : ℝ, F (h ^ 2 + t) * F ((s ^ 2 + (h ^ 2 + t)) + (-(2 * s)) * h) :=
        lintegral_mono fun h ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ h : ℝ, ∫⁻ w : ℝ, F w * F ((s ^ 2 + w) + (-(2 * s)) * h) :=
        lintegral_congr fun h ↦
          lintegral_add_left_eq_self (fun w ↦ F w * F ((s ^ 2 + w) + (-(2 * s)) * h)) (h ^ 2)
    _ = ∫⁻ w : ℝ, ∫⁻ h : ℝ, F w * F ((s ^ 2 + w) + (-(2 * s)) * h) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ w : ℝ, F w * (ENNReal.ofReal |(-(2 * s))⁻¹| * ∫⁻ y, F y) := by
        refine lintegral_congr fun w ↦ ?_
        rw [lintegral_const_mul _ (by fun_prop), lintegral_comp_affine hF _ (by linarith)]
    _ ≤ ∫⁻ w : ℝ, F w * (1 * ∫⁻ y, F y) := by
        gcongr
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_inv, abs_neg, abs_of_pos (by linarith)]
        exact inv_le_one_of_one_le₀ (by linarith)
    _ = (∫⁻ y, F y) ^ 2 := by
        rw [lintegral_mul_const _ hF, one_mul, sq]

-- For measurable `F : ℝ → [0, ∞]` and `‖ξ‖ ≥ 1/2`, the integral over `η ∈ ℝ³` of
-- `F (‖η‖ ^ 2) * F (‖ξ - η‖ ^ 2)` is at most `π` times the square of the integral of `F` over `ℝ`.
private lemma lintegral_bipolar {F : ℝ → ℝ≥0∞} (hF : Measurable F) {ξ : R3} (hξ : 1 / 2 ≤ ‖ξ‖) :
    ∫⁻ η : R3, F (‖η‖ ^ 2) * F (‖ξ - η‖ ^ 2) ≤ ENNReal.ofReal Real.pi * (∫⁻ y, F y) ^ 2 := by
  obtain ⟨U, hU⟩ : ∃ U : R3 ≃ₗᵢ[ℝ] R3, U (EuclideanSpace.single 0 ‖ξ‖) = ξ :=
    ⟨(ℝ ∙ (EuclideanSpace.single 0 ‖ξ‖ - ξ))ᗮ.reflection, Submodule.reflection_sub (by simp)⟩
  rw [← U.measurePreserving.lintegral_comp (by fun_prop)]
  refine le_trans (le_of_eq (lintegral_congr fun η ↦ ?_)) (lintegral_bipolar_axis hF hξ)
  rw [U.norm_map]
  congr 3
  nth_rewrite 1 [← hU]
  rw [← map_sub, U.norm_map]

/-! ### Fourier transforms of integrable functions -/

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma sq_eLpNorm_two {f : E → ℂ} (hf : AEStronglyMeasurable f) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

private lemma eLpNorm_fourier {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_congr_ae (Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 h₁ h₂),
    ← Lp.eNorm_def, ← eLpNorm_congr_ae h₂.coeFn_toLp, ← Lp.eNorm_def, ← ofReal_norm,
    ← ofReal_norm, Lp.norm_fourier_eq]

private lemma continuous_fourier {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hf

private lemma fourierInv_eq_comp_neg (f : E → ℂ) : 𝓕⁻ f = 𝓕 f ∘ Neg.neg :=
  funext fun _ ↦ Real.fourierInv_eq_fourier_neg _ _

private lemma continuous_fourierInv {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  rw [fourierInv_eq_comp_neg]
  exact (continuous_fourier hf).comp continuous_neg

private lemma eLpNorm_fourierInv {f : E → ℂ} (hf : Integrable f) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ f) p volume = eLpNorm (𝓕 f) p volume := by
  rw [fourierInv_eq_comp_neg]
  exact eLpNorm_comp_measurePreserving (continuous_fourier hf).aestronglyMeasurable
    (Measure.measurePreserving_neg _)

private lemma lintegral_fourier_sq {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [← sq_eLpNorm_two h₁.1, ← sq_eLpNorm_two (continuous_fourier h₁).aestronglyMeasurable,
    eLpNorm_fourier h₁ h₂]

private lemma fourier_add' {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hf hg

private lemma fourierInv_add' {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g := by
  simp only [fourierInv_eq_comp_neg, fourier_add' hf hg]
  rfl

private lemma eNorm_fourier_le (f : E → ℂ) (x : E) : ‖𝓕 f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ := by
  rw [Real.fourier_eq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp [Circle.smul_def]

end Fourier

/-! ### The bilinear `L⁴` bound -/

private lemma sq_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c : α → ℝ≥0∞}
    (hb : AEMeasurable b μ) (hc : AEMeasurable c μ) (h : ∀ x, a x ^ 2 ≤ b x * c x) :
    (∫⁻ x, a x ∂μ) ^ 2 ≤ (∫⁻ x, b x ∂μ) * ∫⁻ x, c x ∂μ := by
  have h1 : ∀ x, a x ≤ (b x) ^ (1 / 2 : ℝ) * (c x) ^ (1 / 2 : ℝ) := by
    intro x
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    calc a x = (a x ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
      _ ≤ _ := ENNReal.rpow_le_rpow (h x) (by norm_num)
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hb.pow_const (1 / 2 : ℝ)) (hc.pow_const (1 / 2 : ℝ))
  have h3 : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := by
    intro y; rw [← ENNReal.rpow_mul]; simp
  simp only [h3, Pi.mul_apply] at h2
  calc (∫⁻ x, a x ∂μ) ^ 2
      ≤ ((∫⁻ x, b x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, c x ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact (lintegral_mono h1).trans h2
    _ = _ := by
        rw [← ENNReal.rpow_natCast, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        push_cast
        rw [h3, h3]

/-- `SpecBound F g S c`: every integrable `H : ℝ³ → ℂ` that vanishes outside `S` and satisfies
`‖H η‖ ^ 2 ≤ F (‖η‖ ^ 2) * g η` for all `η` has
`‖𝓕 H‖_4 ≤ c * ((∫⁻ y, F y) ^ (1/2) * (∫⁻ η, g η) ^ (1/2))`. -/
private def SpecBound (F : ℝ → ℝ≥0∞) (g : R3 → ℝ≥0∞) (S : Set R3) (c : ℝ≥0∞) : Prop :=
  ∀ H : R3 → ℂ, Integrable H → (∀ η, ‖H η‖ₑ ^ 2 ≤ F (‖η‖ ^ 2) * g η) → (∀ η, η ∉ S → H η = 0) →
    eLpNorm (𝓕 H) 4 volume ≤ c * ((∫⁻ y, F y) ^ (1 / 2 : ℝ) * (∫⁻ η, g η) ^ (1 / 2 : ℝ))

-- `SpecBound F g S 2` holds if `F` and `g` are measurable with finite integrals and `‖η + ζ‖ ≥ 1/2`
-- for all `η` and `ζ` in `S`.
private lemma specBound_of_sum {F : ℝ → ℝ≥0∞} (hF : Measurable F) {g : R3 → ℝ≥0∞}
    (hg : Measurable g) (hF' : ∫⁻ y, F y ≠ ∞) (hg' : ∫⁻ η, g η ≠ ∞) {S : Set R3}
    (hS : ∀ η ∈ S, ∀ ζ ∈ S, 1 / 2 ≤ ‖η + ζ‖) : SpecBound F g S 2 := by
  intro H hH hb h0
  set A := ∫⁻ y, F y
  set B := ∫⁻ η, g η
  let W : R3 → ℂ := H ⋆[ContinuousLinearMap.mul ℂ ℂ] H
  have hW : Integrable W := hH.integrable_convolution _ hH
  have hWF : ∀ x, 𝓕 W x = 𝓕 H x * 𝓕 H x := Real.fourier_mul_convolution_eq hH hH
  have hpt : ∀ ξ, ‖W ξ‖ₑ ^ 2 ≤ ENNReal.ofReal Real.pi * A ^ 2 * ∫⁻ t, g t * g (ξ - t) := by
    intro ξ
    have h1 : ‖W ξ‖ₑ ≤ ∫⁻ t, ‖H t‖ₑ * ‖H (ξ - t)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      simp
    by_cases hξ : 1 / 2 ≤ ‖ξ‖
    · calc ‖W ξ‖ₑ ^ 2 ≤ (∫⁻ t, ‖H t‖ₑ * ‖H (ξ - t)‖ₑ) ^ 2 := by gcongr
        _ ≤ (∫⁻ t, F (‖t‖ ^ 2) * F (‖ξ - t‖ ^ 2)) * ∫⁻ t, g t * g (ξ - t) := by
          refine sq_lintegral_le (by fun_prop) (by fun_prop) fun t ↦ ?_
          calc (‖H t‖ₑ * ‖H (ξ - t)‖ₑ) ^ 2 = ‖H t‖ₑ ^ 2 * ‖H (ξ - t)‖ₑ ^ 2 := mul_pow _ _ _
            _ ≤ (F (‖t‖ ^ 2) * g t) * (F (‖ξ - t‖ ^ 2) * g (ξ - t)) :=
              mul_le_mul' (hb _) (hb _)
            _ = _ := by ring
        _ ≤ _ := by
          gcongr
          exact lintegral_bipolar hF hξ
    · have h2 : ∀ t, ‖H t‖ₑ * ‖H (ξ - t)‖ₑ = 0 := by
        intro t
        by_contra hne
        have h3 := mul_ne_zero_iff.1 hne
        have h4 := hS t (by by_contra h; exact h3.1 (by simp [h0 t h]))
          (ξ - t) (by by_contra h; exact h3.2 (by simp [h0 _ h]))
        exact hξ (by simpa using h4)
      simp only [h2, lintegral_zero, nonpos_iff_eq_zero] at h1
      simp [h1]
  have hW2 : ∫⁻ ξ, ‖W ξ‖ₑ ^ 2 ≤ ENNReal.ofReal Real.pi * A ^ 2 * B ^ 2 := by
    calc ∫⁻ ξ, ‖W ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, ENNReal.ofReal Real.pi * A ^ 2 * ∫⁻ t, g t * g (ξ - t) := lintegral_mono hpt
      _ = ENNReal.ofReal Real.pi * A ^ 2 * ∫⁻ ξ, ∫⁻ t, g t * g (ξ - t) := by
        rw [lintegral_const_mul]
        fun_prop
      _ = ENNReal.ofReal Real.pi * A ^ 2 * ∫⁻ t, ∫⁻ ξ, g t * g (ξ - t) := by
        rw [lintegral_lintegral_swap (by fun_prop)]
      _ = ENNReal.ofReal Real.pi * A ^ 2 * B ^ 2 := by
        congr 1
        have : ∀ t, ∫⁻ ξ, g t * g (ξ - t) = g t * B := by
          intro t
          rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_right_eq_self g t]
        simp_rw [this]
        rw [lintegral_mul_const _ hg, sq]
  have hWL2 : MemLp W 2 := by
    have h1 : eLpNorm W 2 volume ^ 2 < ∞ := by
      rw [sq_eLpNorm_two hW.1]
      refine hW2.trans_lt ?_
      have := hF'.lt_top
      have := hg'.lt_top
      finiteness
    change eLpNorm W 2 volume < ∞
    simpa using h1
  have h4 : ∫⁻ x, ‖𝓕 H x‖ₑ ^ (4 : ℝ) ≤ ENNReal.ofReal Real.pi * A ^ 2 * B ^ 2 := by
    calc ∫⁻ x, ‖𝓕 H x‖ₑ ^ (4 : ℝ) = ∫⁻ x, ‖𝓕 W x‖ₑ ^ 2 := by
          refine lintegral_congr fun x ↦ ?_
          rw [hWF, eNorm_mul, ← sq, ← pow_mul]
          norm_cast
      _ = ∫⁻ x, ‖W x‖ₑ ^ 2 := lintegral_fourier_sq hW hWL2
      _ ≤ _ := hW2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (continuous_fourier hH).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖𝓕 H x‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
      ≤ (ENNReal.ofReal Real.pi * A ^ 2 * B ^ 2) ^ (1 / 4 : ℝ) := by gcongr
    _ ≤ (2 ^ 4 * A ^ 2 * B ^ 2) ^ (1 / 4 : ℝ) := by
      gcongr
      rw [ENNReal.ofReal_le_iff_le_toReal (by finiteness)]
      simp
      linarith [Real.pi_le_four]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_assoc]
      norm_num

private lemma SpecBound.union {F : ℝ → ℝ≥0∞} {g : R3 → ℝ≥0∞} {S T : Set R3} {c d : ℝ≥0∞}
    (hS : SpecBound F g S c) (hT : SpecBound F g T d) (hSm : MeasurableSet S) :
    SpecBound F g (S ∪ T) (c + d) := by
  intro H hH hb h0
  have h1 : H = S.indicator H + Sᶜ.indicator H := (indicator_self_add_compl S H).symm
  have hle : ∀ (U : Set R3) (η : R3), ‖U.indicator H η‖ₑ ^ 2 ≤ F (‖η‖ ^ 2) * g η := by
    intro U η
    refine le_trans ?_ (hb η)
    gcongr
    exact eNorm_indicator_le_eNorm_self _ _
  rw [h1, fourier_add' (hH.indicator hSm) (hH.indicator hSm.compl), add_mul]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
  · exact hS _ (hH.indicator hSm) (hle S) fun η hη ↦ indicator_of_notMem hη _
  · refine hT _ (hH.indicator hSm.compl) (hle Sᶜ) fun η hη ↦ ?_
    by_cases hS' : η ∈ S
    · exact indicator_of_notMem (by simpa using hS') _
    · rw [indicator_of_mem (by simpa using hS')]
      exact h0 η (by simp [hη, hS'])

-- `SpecBound F g S 12` holds if `F` and `g` are measurable with finite integrals and `S` is the set
-- of all `η` with `‖η‖ ≥ 1/2`.
private lemma specBound_high {F : ℝ → ℝ≥0∞} (hF : Measurable F) {g : R3 → ℝ≥0∞}
    (hg : Measurable g) (hF' : ∫⁻ y, F y ≠ ∞) (hg' : ∫⁻ η, g η ≠ ∞) :
    SpecBound F g {η | 1 / 2 ≤ ‖η‖} 12 := by
  have hm : ∀ (i : Fin 3) (σ : ℝ), MeasurableSet {η : R3 | 1 / 4 ≤ σ * η i} := fun i σ ↦
    measurableSet_le measurable_const (by fun_prop)
  have hG : ∀ (i : Fin 3) (σ : ℝ), |σ| = 1 → SpecBound F g {η | 1 / 4 ≤ σ * η i} 2 := by
    refine fun i σ hσ ↦ specBound_of_sum hF hg hF' hg' fun η hη ζ hζ ↦ ?_
    calc (1 / 2 : ℝ) = 1 / 4 + 1 / 4 := by norm_num
      _ ≤ σ * η i + σ * ζ i := add_le_add hη hζ
      _ = σ * (η + ζ) i := by simp only [PiLp.add_apply]; ring
      _ ≤ |σ * (η + ζ) i| := le_abs_self _
      _ = ‖(η + ζ) i‖ := by rw [abs_mul, hσ, one_mul, Real.norm_eq_abs]
      _ ≤ ‖η + ζ‖ := PiLp.norm_apply_le _ i
  have h1 : |(1 : ℝ)| = 1 := by simp
  have h2 : |(-1 : ℝ)| = 1 := by simp
  have hU := (hG 0 1 h1).union ((hG 0 (-1) h2).union ((hG 1 1 h1).union ((hG 1 (-1) h2).union
    ((hG 2 1 h1).union (hG 2 (-1) h2) (hm _ _)) (hm _ _)) (hm _ _)) (hm _ _)) (hm _ _)
  intro H hH hb h0
  refine (hU H hH hb fun η hη ↦ h0 η fun hη' ↦ hη ?_).trans (le_of_eq ?_)
  · by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, one_mul, neg_mul] at hcon hη'
    have h3 : ‖η‖ ^ 2 < (1 / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2]
    have h4 : (1 / 2 : ℝ) ^ 2 ≤ ‖η‖ ^ 2 := by gcongr
    linarith
  · congr 1
    norm_num

private lemma le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

private lemma eLpNorm_le_of_exponent_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → ℂ} {A : ℝ≥0∞} {r p : ℝ} (hG : AEStronglyMeasurable G μ) (hr : 0 < r) (hrp : r ≤ p)
    (h1 : ∀ x, ‖G x‖ₑ ≤ A) (h2 : eLpNorm G (ENNReal.ofReal r) μ ≤ A) :
    eLpNorm G (ENNReal.ofReal p) μ ≤ A := by
  have hp : 0 < p := hr.trans_le hrp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top hG,
    ENNReal.toReal_ofReal hr.le] at h2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hG,
    ENNReal.toReal_ofReal hp.le]
  have h3 : ∫⁻ x, ‖G x‖ₑ ^ r ∂μ ≤ A ^ r := by
    have := ENNReal.rpow_le_rpow h2 hr.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at this
  calc (∫⁻ x, ‖G x‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ x, A ^ (p - r) * ‖G x‖ₑ ^ r ∂μ) ^ (1 / p) := by
        gcongr with x
        calc ‖G x‖ₑ ^ p = ‖G x‖ₑ ^ (p - r) * ‖G x‖ₑ ^ r := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hr.le, sub_add_cancel]
          _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (h1 x) (by linarith)) le_rfl
    _ = (A ^ (p - r) * ∫⁻ x, ‖G x‖ₑ ^ r ∂μ) ^ (1 / p) := by
        rw [lintegral_const_mul'' _ (by fun_prop)]
    _ ≤ (A ^ (p - r) * A ^ r) ^ (1 / p) := by gcongr
    _ = A := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hr.le, sub_add_cancel,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

-- Let `h ∈ L²` and `0 ≤ L < ∞`, and let `H` be integrable with `‖H η‖ ≤ L * ‖h η‖` for all `η` and
-- `H η = 0` whenever `‖η‖ ≥ 1/2`. Then `‖𝓕 H‖_4 ≤ L * ‖h‖_2`.
private lemma eLpNorm_four_fourier_low {h H : R3 → ℂ} (hh : MemLp h 2) (hH : Integrable H)
    {L : ℝ≥0∞} (hL : L ≠ ∞) (hb : ∀ η, ‖H η‖ₑ ≤ L * ‖h η‖ₑ) (h0 : ∀ η, 1 / 2 ≤ ‖η‖ → H η = 0) :
    eLpNorm (𝓕 H) 4 volume ≤ L * eLpNorm h 2 volume := by
  have hhm := hh.aestronglyMeasurable
  have hH2 : eLpNorm H 2 volume ≤ L * eLpNorm h 2 volume := by
    apply le_of_sq_le
    rw [mul_pow, sq_eLpNorm_two hH.1, sq_eLpNorm_two hhm, ← lintegral_const_mul'' _ (by fun_prop)]
    refine lintegral_mono fun x ↦ ?_
    rw [← mul_pow]
    gcongr
    exact hb x
  have hHL2 : MemLp H 2 := hH2.trans_lt (ENNReal.mul_lt_top hL.lt_top hh)
  have h2 : eLpNorm (𝓕 H) 2 volume ≤ L * eLpNorm h 2 volume := by
    rwa [eLpNorm_fourier hH hHL2]
  have h1 : ∀ x, ‖𝓕 H x‖ₑ ≤ L * eLpNorm h 2 volume := by
    refine fun x ↦ (eNorm_fourier_le H x).trans (le_of_sq_le ?_)
    have hB : MeasurableSet (Metric.ball (0 : R3) (1 / 2)) := measurableSet_ball
    calc (∫⁻ η, ‖H η‖ₑ) ^ 2
        ≤ (∫⁻ η, L ^ 2 * ‖h η‖ₑ ^ 2) * ∫⁻ η, (Metric.ball (0 : R3) (1 / 2)).indicator 1 η := by
          refine sq_lintegral_le (by fun_prop) (measurable_one.indicator hB).aemeasurable
            fun η ↦ ?_
          by_cases hη : 1 / 2 ≤ ‖η‖
          · simp [h0 η hη]
          · rw [indicator_of_mem (by simpa using hη), Pi.one_apply, mul_one, ← mul_pow]
            gcongr
            exact hb η
      _ ≤ (∫⁻ η, L ^ 2 * ‖h η‖ₑ ^ 2) * 1 := by
          gcongr
          rw [lintegral_indicator_one hB, EuclideanSpace.volume_ball_fin_three,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          linarith [Real.pi_le_four]
      _ = _ := by
          rw [mul_one, mul_pow, sq_eLpNorm_two hhm, lintegral_const_mul'' _ (by fun_prop)]
  have := eLpNorm_le_of_exponent_le (r := 2) (p := 4) (continuous_fourier hH).aestronglyMeasurable
    (by norm_num) (by norm_num) h1 (by simpa using h2)
  simpa using this

-- Let `F : ℝ → [0, ∞]` be measurable with finite integral, let `m` and `h` be measurable with
-- `h ∈ L²` and `m * h` integrable, and let `0 ≤ L < ∞` and `0 ≤ A ≤ ∞`. If
-- `‖m η‖ ^ 2 ≤ F (‖η‖ ^ 2)` for all `η`, `‖m η‖ ≤ L` whenever `‖η‖ < 1/2`, and the integral of
-- `‖m‖ ^ 2` is at most `A ^ 2`, then `‖𝓕 (m * h)‖_p ≤ (12 * (∫⁻ y, F y) ^ (1/2) + L + A) * ‖h‖_2`
-- for `4 ≤ p < ∞`.
private lemma eLpNorm_multiplier_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF' : ∫⁻ y, F y ≠ ∞)
    {m h : R3 → ℂ} (hm : Measurable m) (hh : Measurable h) (hh2 : MemLp h 2)
    (hmh : Integrable (fun η ↦ m η * h η)) (hb : ∀ η, ‖m η‖ₑ ^ 2 ≤ F (‖η‖ ^ 2))
    {L A : ℝ≥0∞} (hL : L ≠ ∞) (hlow : ∀ η, ‖η‖ < 1 / 2 → ‖m η‖ₑ ≤ L)
    (hA : ∫⁻ η, ‖m η‖ₑ ^ 2 ≤ A ^ 2) {p : ℝ} (hp : 4 ≤ p) :
    eLpNorm (𝓕 (fun η ↦ m η * h η)) (ENNReal.ofReal p) volume ≤
      (12 * (∫⁻ y, F y) ^ (1 / 2 : ℝ) + L + A) * eLpNorm h 2 volume := by
  set H : R3 → ℂ := fun η ↦ m η * h η
  have hhm := hh2.aestronglyMeasurable
  have hs : (∫⁻ η, ‖h η‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm h 2 volume := by
    rw [← sq_eLpNorm_two hhm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have hg' : ∫⁻ η, ‖h η‖ₑ ^ 2 ≠ ∞ := by
    rw [← sq_eLpNorm_two hhm]
    exact ENNReal.pow_ne_top hh2.ne
  let S : Set R3 := {η | 1 / 2 ≤ ‖η‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have h4 : eLpNorm (𝓕 H) 4 volume ≤
      (12 * (∫⁻ y, F y) ^ (1 / 2 : ℝ) + L) * eLpNorm h 2 volume := by
    have h1 : H = S.indicator H + Sᶜ.indicator H := (indicator_self_add_compl S H).symm
    rw [h1, fourier_add' (hmh.indicator hS) (hmh.indicator hS.compl), add_mul]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [← hs, mul_assoc]
      refine specBound_high (F := F) (g := fun η ↦ ‖h η‖ₑ ^ 2) hF (by fun_prop) hF' hg' _
        (hmh.indicator hS) (fun η ↦ ?_) (fun η hη ↦ indicator_of_notMem hη _)
      calc ‖S.indicator H η‖ₑ ^ 2 ≤ ‖H η‖ₑ ^ 2 := by
            gcongr; exact eNorm_indicator_le_eNorm_self _ _
        _ = ‖m η‖ₑ ^ 2 * ‖h η‖ₑ ^ 2 := by simp only [H, eNorm_mul, mul_pow]
        _ ≤ _ := by gcongr; exact hb η
    · refine eLpNorm_four_fourier_low hh2 (hmh.indicator hS.compl) hL (fun η ↦ ?_)
        (fun η hη ↦ indicator_of_notMem (by simpa [S] using hη) _)
      by_cases hη : η ∈ S
      · rw [indicator_of_notMem (by simpa using hη)]; simp
      · rw [indicator_of_mem (by simpa using hη)]
        simp only [H, eNorm_mul]
        gcongr
        exact hlow η (by simpa [S] using hη)
  have h1 : ∀ x, ‖𝓕 H x‖ₑ ≤ A * eLpNorm h 2 volume := by
    refine fun x ↦ (eNorm_fourier_le H x).trans (le_of_sq_le ?_)
    calc (∫⁻ η, ‖H η‖ₑ) ^ 2 ≤ (∫⁻ η, ‖m η‖ₑ ^ 2) * ∫⁻ η, ‖h η‖ₑ ^ 2 := by
          refine sq_lintegral_le (by fun_prop) (by fun_prop) fun η ↦ ?_
          simp only [H, eNorm_mul, mul_pow, le_refl]
      _ ≤ _ := by
          rw [mul_pow, sq_eLpNorm_two hhm]
          gcongr
  refine eLpNorm_le_of_exponent_le (r := 4) (p := p) (continuous_fourier hmh).aestronglyMeasurable
    (by norm_num) hp (fun x ↦ (h1 x).trans (mul_le_mul' le_add_self le_rfl)) ?_
  rw [ENNReal.ofReal_ofNat]
  exact h4.trans (mul_le_mul' le_self_add le_rfl)

/-! ### Convolution and localisation to balls -/

/-- The convolution `x ↦ ∫ f(y) K(x - y) dy` of complex functions on `ℝ³`. -/
private noncomputable abbrev conv (f K : R3 → ℂ) : R3 → ℂ := f ⋆[ContinuousLinearMap.mul ℂ ℂ] K

private lemma conv_apply (f K : R3 → ℂ) (x : R3) : conv f K x = ∫ y, f y * K (x - y) := rfl

private lemma aestronglyMeasurable_conv {f K : R3 → ℂ} (hf : AEStronglyMeasurable f)
    (hK : AEStronglyMeasurable K) : AEStronglyMeasurable (conv f K) := hf.convolution _ hK

-- Young's inequality: `‖conv f K‖_p ≤ ‖f‖_p * ∫⁻ x, ‖K x‖ₑ` for a.e. strongly measurable `f` and
-- `K` and `1 ≤ p < ∞`.
private lemma eLpNorm_conv_le {f K : R3 → ℂ} (hf : AEStronglyMeasurable f)
    (hK : AEStronglyMeasurable K) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (conv f K) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume * ∫⁻ x, ‖K x‖ₑ := by
  have hp0 : 0 < p := by linarith
  have hne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top
      (aestronglyMeasurable_conv hf hK),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]
  have h := YoungConvolution.lintegral_convolution_rpow_le (μ := (volume : Measure R3))
    hf.eNorm hK.eNorm hp le_rfl hp (by ring)
  simp only [ENNReal.rpow_one, div_one] at h
  refine le_trans ?_ h
  gcongr with x
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  rw [lconvolution_def]
  refine lintegral_congr fun y ↦ ?_
  simp [sub_eq_neg_add]

private lemma integrable_conv_integrand {f K : R3 → ℂ} (hf : AEStronglyMeasurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hK : Integrable K) (x : R3) :
    Integrable (fun y ↦ f y * K (x - y)) :=
  (hK.comp_sub_left x).bdd_mul hf (Eventually.of_forall hM)

private lemma conv_add {f K₁ K₂ : R3 → ℂ} (hf : AEStronglyMeasurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (h₁ : Integrable K₁) (h₂ : Integrable K₂) :
    conv f (K₁ + K₂) = conv f K₁ + conv f K₂ := by
  ext x
  simp only [conv_apply, Pi.add_apply, mul_add]
  exact integral_add (integrable_conv_integrand hf hM h₁ x) (integrable_conv_integrand hf hM h₂ x)

private lemma lintegral_lintegral_ball {G : R3 → ℝ≥0∞} (hG : AEMeasurable G) (r : ℝ) :
    ∫⁻ z : R3, ∫⁻ x in Metric.ball z r, G x = volume (Metric.ball (0 : R3) r) * ∫⁻ x, G x := by
  have hm : MeasurableSet {q : R3 × R3 | dist q.2 q.1 < r} :=
    measurableSet_lt (by fun_prop) measurable_const
  calc ∫⁻ z : R3, ∫⁻ x in Metric.ball z r, G x
      = ∫⁻ z : R3, ∫⁻ x, {q : R3 × R3 | dist q.2 q.1 < r}.indicator (fun q ↦ G q.2) (z, x) := by
        refine lintegral_congr fun z ↦ ?_
        rw [← lintegral_indicator measurableSet_ball]
        rfl
    _ = ∫⁻ x : R3, ∫⁻ z, {q : R3 × R3 | dist q.2 q.1 < r}.indicator (fun q ↦ G q.2) (z, x) :=
        lintegral_lintegral_swap
          ((hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator hm)
    _ = ∫⁻ x : R3, G x * volume (Metric.ball (0 : R3) r) := by
        refine lintegral_congr fun x ↦ ?_
        have : ∀ z, {q : R3 × R3 | dist q.2 q.1 < r}.indicator (fun q ↦ G q.2) (z, x) =
            (Metric.ball x r).indicator (fun _ ↦ G x) z := by
          intro z
          simp only [indicator, mem_ofPred_eq, Metric.mem_ball, dist_comm]
        simp_rw [this]
        rw [lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball_center]
    _ = _ := by rw [lintegral_mul_const'' _ hG, mul_comm]

-- Let `K` be integrable, `ρ > 0` and `1 ≤ p < ∞`. Write `B z r` for the open ball of radius `r`
-- about `z`, and let the integral of `‖K‖` outside `B 0 ρ` be at most `t`. Suppose that for every
-- `z` and every bounded measurable `g` that vanishes outside `B z (2ρ)`, the `Lᵖ` norm of
-- `conv g K` on `B z ρ` is at most `N * ‖g‖_p`. Then `‖conv f K‖_p ≤ (8 * (N + t) + t) * ‖f‖_p` for
-- every bounded measurable `f`.
private lemma eLpNorm_conv_le_of_local {K : R3 → ℂ} (hK : Integrable K) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ} (hp : 1 ≤ p) {N t : ℝ≥0∞} (ht : ∫⁻ x in (Metric.ball 0 ρ)ᶜ, ‖K x‖ₑ ≤ t)
    (hN : ∀ z : R3, ∀ g : R3 → ℂ, Measurable g → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
      (∀ x, x ∉ Metric.ball z (2 * ρ) → g x = 0) →
      eLpNorm ((Metric.ball z ρ).indicator (conv g K)) (ENNReal.ofReal p) volume ≤
        N * eLpNorm g (ENNReal.ofReal p) volume)
    {f : R3 → ℂ} (hf : Measurable f) (hfb : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    eLpNorm (conv f K) (ENNReal.ofReal p) volume ≤
      (8 * (N + t) + t) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM⟩ := hfb
  have hp0 : 0 < p := by linarith
  have hne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  set B : Set R3 := Metric.ball 0 ρ
  have hB : MeasurableSet B := measurableSet_ball
  set Kn := B.indicator K
  set Kf := Bᶜ.indicator K
  have hKn : Integrable Kn := hK.indicator hB
  have hKf : Integrable Kf := hK.indicator hB.compl
  have hKsum : K = Kn + Kf := (indicator_self_add_compl B K).symm
  have hKft : ∫⁻ x, ‖Kf x‖ₑ ≤ t := by
    refine le_trans (le_of_eq ?_) ht
    rw [← lintegral_indicator hB.compl]
    refine lintegral_congr fun x ↦ ?_
    simp only [Kf, eNorm_indicator_eq_indicator_eNorm]
  have hsplit : ∀ g : R3 → ℂ, AEStronglyMeasurable g → (∀ x, ‖g x‖ ≤ M) →
      conv g K = conv g Kn + conv g Kf := by
    intro g hg hgM
    nth_rewrite 1 [hKsum]
    exact conv_add hg hgM hKn hKf
  have hfar : ∀ g : R3 → ℂ, AEStronglyMeasurable g →
      eLpNorm (conv g Kf) (ENNReal.ofReal p) volume ≤ t * eLpNorm g (ENNReal.ofReal p) volume := by
    intro g hg
    refine (eLpNorm_conv_le hg hKf.1 hp).trans ?_
    rw [mul_comm]
    gcongr
  -- the bound on each ball
  have hz : ∀ z : R3, ∫⁻ x in Metric.ball z ρ, ‖conv f Kn x‖ₑ ^ p ≤
      (N + t) ^ p * ∫⁻ y in Metric.ball z (2 * ρ), ‖f y‖ₑ ^ p := by
    intro z
    set g : R3 → ℂ := (Metric.ball z (2 * ρ)).indicator f with hgdef
    have hgm : Measurable g := hf.indicator measurableSet_ball
    have hgM : ∀ x, ‖g x‖ ≤ M := fun x ↦ (norm_indicator_le_norm_self _ _).trans (hM x)
    have h1 : (Metric.ball z ρ).indicator (conv f Kn) =
        (Metric.ball z ρ).indicator (conv g K) - (Metric.ball z ρ).indicator (conv g Kf) := by
      ext x
      by_cases hx : x ∈ Metric.ball z ρ
      · simp only [Pi.sub_apply, indicator_of_mem hx, hsplit g hgm.aestronglyMeasurable hgM,
          Pi.add_apply, add_sub_cancel_right]
        simp only [conv_apply]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Metric.ball z (2 * ρ)
        · simp only [hgdef, indicator_of_mem hy]
        · have : x - y ∉ B := by
            simp only [B, Metric.mem_ball, dist_zero_right] at *
            intro h
            apply hy
            calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
              _ < ρ + ρ := by
                rw [dist_comm y x, dist_eq_norm]; gcongr
              _ = 2 * ρ := by ring
          simp only [Kn, indicator_of_notMem this, mul_zero]
      · simp [indicator_of_notMem hx]
    have h2 : eLpNorm ((Metric.ball z ρ).indicator (conv f Kn)) (ENNReal.ofReal p) volume ≤
        (N + t) * eLpNorm g (ENNReal.ofReal p) volume := by
      rw [h1, add_mul]
      refine (eLpNorm_sub_le hP1).trans (add_le_add ?_ ?_)
      · exact hN z g hgm ⟨M, hgM⟩ fun x hx ↦ indicator_of_notMem hx _
      · exact (eLpNorm_indicator_le _ measurableSet_ball.nullMeasurableSet).trans
          (hfar g hgm.aestronglyMeasurable)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top
        ((aestronglyMeasurable_conv hf.aestronglyMeasurable hKn.1).indicator measurableSet_ball),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hgm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at h2
    have h3 := ENNReal.rpow_le_rpow h2 hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h3
    have h4 : ∀ (r : ℝ) (u : R3 → ℂ), ∫⁻ x, ‖(Metric.ball z r).indicator u x‖ₑ ^ p =
        ∫⁻ x in Metric.ball z r, ‖u x‖ₑ ^ p := by
      intro r u
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball z r
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, hp0]
    rwa [h4, hgdef, h4] at h3
  -- average over the centres
  have hnear : eLpNorm (conv f Kn) (ENNReal.ofReal p) volume ≤
      8 * (N + t) * eLpNorm f (ENNReal.ofReal p) volume := by
    have hv0 : volume B ≠ 0 := (Metric.measure_ball_pos volume _ hρ).ne'
    have hvt : volume B ≠ ∞ := measure_ball_lt_top.ne
    have hv8 : volume (Metric.ball (0 : R3) (2 * ρ)) = 8 * volume B := by
      simp only [B, EuclideanSpace.volume_ball_fin_three]
      rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ← mul_assoc]
      norm_num
    have hcm := aestronglyMeasurable_conv hf.aestronglyMeasurable hKn.1
    have h5 : volume B * ∫⁻ x, ‖conv f Kn x‖ₑ ^ p ≤
        volume B * (8 * (N + t) ^ p * ∫⁻ y, ‖f y‖ₑ ^ p) := by
      rw [← lintegral_lintegral_ball (hcm.eNorm.pow_const p) ρ]
      calc _ ≤ ∫⁻ z : R3, (N + t) ^ p * ∫⁻ y in Metric.ball z (2 * ρ), ‖f y‖ₑ ^ p :=
            lintegral_mono hz
        _ = ∫⁻ z : R3, ∫⁻ y in Metric.ball z (2 * ρ), (N + t) ^ p * ‖f y‖ₑ ^ p :=
            lintegral_congr fun z ↦ (lintegral_const_mul _ (by fun_prop)).symm
        _ = _ := by
            rw [lintegral_lintegral_ball (by fun_prop), hv8, lintegral_const_mul _ (by fun_prop)]
            ring
    have h6 := (ENNReal.mul_le_mul_iff_right hv0 hvt).1 h5
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hcm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    calc _ ≤ (8 * (N + t) ^ p * ∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by gcongr
      _ = 8 ^ (1 / p) * (N + t) * (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ _ := by
        gcongr
        calc (8 : ℝ≥0∞) ^ (1 / p) ≤ 8 ^ (1 : ℝ) := by
              refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              rw [div_le_one hp0]; exact hp
          _ = 8 := ENNReal.rpow_one _
  rw [hsplit f hf.aestronglyMeasurable hM, add_mul]
  exact (eLpNorm_add_le hP1).trans (add_le_add hnear (hfar f hf.aestronglyMeasurable))

-- For integrable `m` and `g`, `conv g (𝓕⁻ m) = 𝓕⁻ (m * 𝓕 g)`.
private lemma conv_fourierInv {m g : R3 → ℂ} (hm : Integrable m) (hg : Integrable g) :
    conv g (𝓕⁻ m) = 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 g ξ) := by
  ext x
  have hflip : (innerₗ R3).flip = innerₗ R3 := by
    ext x y
    exact real_inner_comm x y
  let G : R3 → ℂ := fun ξ ↦ cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) * m ξ
  have hG : Integrable G := by
    refine hm.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure R3)) (ν := (volume : Measure R3)) (L := innerₗ R3)
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hg hG
  rw [hflip] at h
  change ∫ ξ, 𝓕 g ξ • G ξ = ∫ y, g y • 𝓕 G y at h
  have h1 : ∀ y, 𝓕 G y = 𝓕⁻ m (x - y) := by
    intro y
    rw [Real.fourier_eq', Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [G, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]
    congr 2
    push_cast
    ring
  rw [conv_apply, Real.fourierInv_eq']
  simp only [h1, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [G, smul_eq_mul]
  ring

/-! ### The Laplace representation of `u₊^λ` and its pieces -/

/-- The weight `Γ(λ+1) (1 + 2πiτ)^{-(λ+1)}` on the line `1 + 2πiτ`. -/
private noncomputable def laplaceWeight (lam τ : ℝ) : ℂ :=
  Complex.Gamma (lam + 1 : ℝ) * tauL 1 (2 * Real.pi * τ) ^ (-((lam + 1 : ℝ) : ℂ))

private lemma fourier_gL_eq {lam : ℝ} (hl : 0 < lam) :
    𝓕 (gL (lam + 1) 1) = laplaceWeight lam :=
  funext fun τ ↦ fourier_gL (by linarith) one_pos τ

private lemma gL_eq {lam : ℝ} (hl : 0 < lam) :
    gL (lam + 1) 1 = fun u : ℝ ↦ ((max u 0 ^ lam : ℝ) : ℂ) * cexp (-u) := by
  ext u
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · have hu' : (0 : ℝ) < u := hu
    simp only [gL, indicator_of_mem hu, max_eq_left hu'.le, Complex.ofReal_cpow hu'.le]
    push_cast
    rw [add_sub_cancel_right, one_mul]
  · have hu' : u ≤ 0 := not_lt.1 hu
    simp [gL, indicator_of_notMem hu, max_eq_right hu', Real.zero_rpow hl.ne']

private lemma tauL_eq (τ : ℝ) : tauL 1 (2 * Real.pi * τ) = 1 + 2 * Real.pi * τ * I := by
  simp [tauL]

-- For `λ > 0` and `u ∈ ℝ`, the integral over `τ ∈ ℝ` of `laplaceWeight λ τ * e^((1 + 2πiτ) u)` is
-- `u₊^λ`.
private lemma integral_laplaceWeight {lam : ℝ} (hl : 0 < lam) (u : ℝ) :
    ∫ τ : ℝ, laplaceWeight lam τ * cexp (tauL 1 (2 * Real.pi * τ) * u) =
      ((max u 0 ^ lam : ℝ) : ℂ) := by
  have hc : Continuous (gL (lam + 1) 1) := by
    rw [gL_eq hl]
    have : Continuous fun u : ℝ ↦ max u 0 ^ lam :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hl.le
    fun_prop
  have h := congrFun (hc.fourierInv_fourier_eq (integrable_gL (by linarith) one_pos)
    (integrable_fourier_gL (by linarith) one_pos)) u
  rw [fourier_gL_eq hl, gL_eq hl, Real.fourierInv_eq'] at h
  have h2 : ∀ τ : ℝ, laplaceWeight lam τ * cexp (tauL 1 (2 * Real.pi * τ) * u) =
      cexp u * (cexp (↑(2 * Real.pi * ⟪τ, u⟫) * I) • laplaceWeight lam τ) := by
    intro τ
    rw [tauL_eq, smul_eq_mul, mul_comm (laplaceWeight lam τ), ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  simp_rw [h2]
  rw [integral_const_mul, h, mul_left_comm, ← Complex.exp_add]
  simp

private lemma integrable_laplaceWeight {lam : ℝ} (hl : 0 < lam) :
    Integrable (laplaceWeight lam) := by
  rw [← fourier_gL_eq hl]
  exact integrable_fourier_gL (by linarith) one_pos

private lemma half_le_norm_tauL (τ : ℝ) : (1 + |τ|) / 2 ≤ ‖tauL 1 (2 * Real.pi * τ)‖ := by
  have h1 := le_norm_tauL 1 (2 * Real.pi * τ)
  have h2 := abs_le_norm_tauL 1 (2 * Real.pi * τ)
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
  rw [abs_one] at h1
  have : |τ| ≤ 2 * Real.pi * |τ| := by
    nlinarith [abs_nonneg τ, Real.pi_gt_three]
  linarith

private lemma norm_tauL_le (τ : ℝ) : ‖tauL 1 (2 * Real.pi * τ)‖ ≤ 2 * Real.pi * (1 + |τ|) := by
  rw [tauL_eq]
  calc ‖(1 : ℂ) + 2 * Real.pi * τ * I‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * Real.pi * τ * I‖ :=
        norm_add_le _ _
    _ = 1 + 2 * Real.pi * |τ| := by simp [abs_of_pos Real.pi_pos]
    _ ≤ _ := by nlinarith [Real.pi_gt_three]

private lemma norm_laplaceWeight {lam : ℝ} (hl : 0 < lam) (τ : ℝ) :
    ‖laplaceWeight lam τ‖ =
      Real.Gamma (lam + 1) * ‖tauL 1 (2 * Real.pi * τ)‖ ^ (-(lam + 1)) := by
  rw [laplaceWeight, norm_mul, norm_tauL_cpow, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]

/-- `IsPiece R a b`: `R ≥ 1`, `a ≤ b`, the interval `[a, b]` has length at most `R`, and
`R ≤ 1 + |τ| ≤ 2R` for all `τ` in it. -/
private structure IsPiece (R a b : ℝ) : Prop where
  one_le : 1 ≤ R
  le : a ≤ b
  len : b - a ≤ R
  lo : ∀ τ ∈ Icc a b, R ≤ 1 + |τ|
  hi : ∀ τ ∈ Icc a b, 1 + |τ| ≤ 2 * R

private lemma IsPiece.pos {R a b : ℝ} (h : IsPiece R a b) : 0 < R := by linarith [h.one_le]

private lemma IsPiece.tauL_rpow_le {R a b : ℝ} (h : IsPiece R a b) {q : ℝ} (hq : 0 ≤ q) {τ : ℝ}
    (hτ : τ ∈ Icc a b) : ‖tauL 1 (2 * Real.pi * τ)‖ ^ (-q) ≤ (R / 2) ^ (-q) := by
  have hR := h.pos
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  linarith [half_le_norm_tauL τ, h.lo τ hτ]

/-- `Γ(λ+1) (R/2)^(-(λ+1))`. For `λ > 0` and `IsPiece R a b`, `‖truncWeight λ a b τ‖` is at most
this number for `τ ∈ (a, b]` and `0` for all other `τ` (`IsPiece.norm_truncWeight_le`). -/
private noncomputable def weightBound (lam R : ℝ) : ℝ :=
  Real.Gamma (lam + 1) * (R / 2) ^ (-(lam + 1))

private lemma weightBound_pos {lam R : ℝ} (hl : 0 < lam) (hR : 0 < R) : 0 < weightBound lam R := by
  have : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  unfold weightBound
  positivity

/-- `laplaceWeight λ` on `(a, b]`, and `0` elsewhere. -/
private noncomputable def truncWeight (lam a b : ℝ) : ℝ → ℂ :=
  (Ioc a b).indicator (laplaceWeight lam)

/-- The one-dimensional symbol: the integral over `τ ∈ (a, b]` of
`laplaceWeight λ τ * e^(2πiτu)`. -/
private noncomputable def lineSymbol (lam a b u : ℝ) : ℂ := 𝓕⁻ (truncWeight lam a b) u

private lemma integrable_truncWeight {lam : ℝ} (hl : 0 < lam) (a b : ℝ) :
    Integrable (truncWeight lam a b) :=
  (integrable_laplaceWeight hl).indicator measurableSet_Ioc

private lemma IsPiece.norm_truncWeight_le {R a b lam : ℝ} (h : IsPiece R a b) (hl : 0 < lam)
    (τ : ℝ) :
    ‖truncWeight lam a b τ‖ ≤ (Ioc a b).indicator (fun _ ↦ weightBound lam R) τ := by
  by_cases hτ : τ ∈ Ioc a b
  · simp only [truncWeight, indicator_of_mem hτ]
    rw [norm_laplaceWeight hl]
    exact mul_le_mul_of_nonneg_left (h.tauL_rpow_le (by linarith) (Ioc_subset_Icc_self hτ))
      (Real.Gamma_pos_of_pos (by linarith)).le
  · simp [truncWeight, indicator_of_notMem hτ]

private lemma continuous_lineSymbol {lam : ℝ} (hl : 0 < lam) (a b : ℝ) :
    Continuous (lineSymbol lam a b) :=
  continuous_fourierInv (integrable_truncWeight hl a b)

private lemma IsPiece.norm_lineSymbol_le {R a b lam : ℝ} (h : IsPiece R a b) (hl : 0 < lam)
    (u : ℝ) : ‖lineSymbol lam a b u‖ ≤ weightBound lam R * R := by
  have hc := weightBound_pos hl h.pos
  rw [lineSymbol, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  calc ∫ τ, ‖truncWeight lam a b τ‖ ≤ ∫ τ, (Ioc a b).indicator (fun _ ↦ weightBound lam R) τ :=
        integral_mono (integrable_truncWeight hl a b).norm
          ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)))
          (h.norm_truncWeight_le hl)
    _ = (b - a) * weightBound lam R := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,
          Real.volume_real_Ioc_of_le h.le]
    _ ≤ _ := by
        rw [mul_comm]
        gcongr
        exact h.len

-- If `IsPiece R a b` and `λ > 0`, then the integral over `u ∈ ℝ` of `‖lineSymbol λ a b u‖ ^ 2` is
-- at most `(weightBound λ R * √R) ^ 2`.
private lemma IsPiece.lintegral_lineSymbol_sq_le {R a b lam : ℝ} (h : IsPiece R a b)
    (hl : 0 < lam) :
    ∫⁻ u, ‖lineSymbol lam a b u‖ₑ ^ 2 ≤ ENNReal.ofReal ((weightBound lam R * √R) ^ 2) := by
  have hR := h.pos
  have hc := weightBound_pos hl hR
  have hi := integrable_truncWeight hl a b
  have h2 : MemLp (truncWeight lam a b) 2 := by
    have h1 : MemLp ((Ioc a b).indicator (fun _ ↦ weightBound lam R)) 2 (volume : Measure ℝ) :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr (by simp))
    exact h1.mono' hi.1 (Eventually.of_forall (h.norm_truncWeight_le hl))
  have h3 : ∫⁻ u, ‖lineSymbol lam a b u‖ₑ ^ 2 = ∫⁻ u, ‖truncWeight lam a b u‖ₑ ^ 2 := by
    have h4 : lineSymbol lam a b = 𝓕⁻ (truncWeight lam a b) := rfl
    rw [← sq_eLpNorm_two (continuous_lineSymbol hl a b).aestronglyMeasurable, h4,
      eLpNorm_fourierInv hi, eLpNorm_fourier hi h2, sq_eLpNorm_two hi.1]
  rw [h3]
  calc ∫⁻ τ, ‖truncWeight lam a b τ‖ₑ ^ 2
      ≤ ∫⁻ τ, (Ioc a b).indicator (fun _ ↦ ENNReal.ofReal (weightBound lam R ^ 2)) τ := by
        refine lintegral_mono fun τ ↦ ?_
        by_cases hτ : τ ∈ Ioc a b
        · have := h.norm_truncWeight_le hl τ
          simp only [indicator_of_mem hτ] at this ⊢
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          gcongr
        · simp [truncWeight, indicator_of_notMem hτ]
    _ = ENNReal.ofReal (weightBound lam R ^ 2) * ENNReal.ofReal (b - a) := by
        rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
    _ ≤ _ := by
        rw [mul_pow, Real.sq_sqrt hR.le, ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact h.len

-- If `IsPiece R a b`, `λ > 0` and `u ≥ 3/4`, then
-- `‖lineSymbol λ a b u‖ ≤ weightBound λ R * (4 * (λ + 2))`.
private lemma IsPiece.norm_lineSymbol_le_of_ge {R a b lam : ℝ} (h : IsPiece R a b) (hl : 0 < lam)
    {u : ℝ} (hu : 3 / 4 ≤ u) :
    ‖lineSymbol lam a b u‖ ≤ weightBound lam R * (4 * (lam + 2)) := by
  have hR := h.pos
  have hG : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hu0 : (0 : ℝ) < u := by linarith
  set c : ℂ := -((lam + 1 : ℝ) : ℂ) with hc
  set X : ℝ := (R / 2) ^ (-(lam + 1)) with hX
  have hX0 : 0 < X := by positivity
  let E : ℝ → ℂ := fun τ ↦ cexp (2 * Real.pi * τ * u * I)
  let G : ℝ → ℂ := fun τ ↦ E τ * tauL 1 (2 * Real.pi * τ) ^ c
  let G₂ : ℝ → ℂ := fun τ ↦ E τ * tauL 1 (2 * Real.pi * τ) ^ (c - 1)
  have hE : ∀ τ, ‖E τ‖ = 1 := by
    intro τ
    have : (2 * Real.pi * τ * u * I : ℂ) = ((2 * Real.pi * τ * u : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [E, this, Complex.norm_exp_ofReal_mul_I]
  have hEc : Continuous E := by fun_prop
  have hGc : Continuous G := hEc.mul ((continuous_tauL_cpow one_pos _).comp (by fun_prop))
  have hG₂c : Continuous G₂ := hEc.mul ((continuous_tauL_cpow one_pos _).comp (by fun_prop))
  have hd : ∀ τ : ℝ, HasDerivAt G (2 * Real.pi * I * (u * G τ + c * G₂ τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun z : ℂ ↦ cexp (2 * Real.pi * z * u * I))
        (cexp (2 * Real.pi * τ * u * I) * (2 * Real.pi * u * I)) (τ : ℂ) := by
      refine HasDerivAt.cexp ?_
      simpa using
        ((((hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi : ℂ)).mul_const (u : ℂ)).mul_const I)
    have h2 : HasDerivAt (fun z : ℂ ↦ (1 + 2 * Real.pi * z * I) ^ c)
        (c * (1 + 2 * Real.pi * τ * I) ^ (c - 1) * (2 * Real.pi * I)) (τ : ℂ) := by
      have h3 : HasDerivAt (fun z : ℂ ↦ 1 + 2 * Real.pi * z * I) (2 * Real.pi * I) (τ : ℂ) := by
        simpa using
          (((hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi : ℂ)).mul_const I).const_add 1
      refine h3.cpow_const ?_
      rw [← tauL_eq]
      exact tauL_mem_slitPlane one_pos _
    have h4 := (h1.mul h2).comp_ofReal
    have h5 : G = fun τ : ℝ ↦ ((fun z : ℂ ↦ cexp (2 * Real.pi * z * u * I)) *
        fun z : ℂ ↦ (1 + 2 * Real.pi * z * I) ^ c) (τ : ℂ) := by
      ext τ
      simp only [G, E, tauL_eq, Pi.mul_apply]
    rw [h5]
    convert h4 using 1
    simp only [G₂, E, tauL_eq, Pi.mul_apply]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun τ _ ↦ hd τ) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hGc.intervalIntegrable _ _).const_mul _) ((hG₂c.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hGn : ∀ τ ∈ Icc a b, ‖G τ‖ ≤ X := by
    intro τ hτ
    simp only [G, norm_mul, hE, one_mul, hc, norm_tauL_cpow]
    exact h.tauL_rpow_le (by linarith) hτ
  have hG₂n : ∀ τ ∈ Icc a b, ‖G₂ τ‖ ≤ X * (2 / R) := by
    intro τ hτ
    have h1 : c - 1 = -((lam + 2 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
    simp only [G₂, norm_mul, hE, one_mul, h1, norm_tauL_cpow]
    refine (h.tauL_rpow_le (by linarith) hτ).trans (le_of_eq ?_)
    rw [show -(lam + 2) = -(lam + 1) - 1 by ring, Real.rpow_sub_one (by positivity), hX]
    field_simp
  have hI₂ : ‖∫ τ in a..b, G₂ τ‖ ≤ 2 * X := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := G₂)
      (C := X * (2 / R)) (fun τ hτ ↦ hG₂n τ (by
        rw [uIoc_of_le h.le] at hτ; exact Ioc_subset_Icc_self hτ))
    rw [abs_of_nonneg (by linarith [h.le])] at h1
    calc _ ≤ X * (2 / R) * (b - a) := h1
      _ ≤ X * (2 / R) * R := by gcongr; exact h.len
      _ = 2 * X := by field_simp
  have hcn : ‖c‖ = lam + 1 := by
    rw [hc, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hmain : (2 * Real.pi) * u * ‖∫ τ in a..b, G τ‖ ≤
      2 * X + (2 * Real.pi) * ((lam + 1) * (2 * X)) := by
    have h1 : (2 * Real.pi * I) * (u * ∫ τ in a..b, G τ) =
        (G b - G a) - (2 * Real.pi * I) * (c * ∫ τ in a..b, G₂ τ) := by
      rw [← hint]; ring
    have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    calc (2 * Real.pi) * u * ‖∫ τ in a..b, G τ‖
        = ‖(2 * Real.pi * I) * (u * ∫ τ in a..b, G τ)‖ := by
          rw [norm_mul, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le, mul_assoc]
      _ ≤ ‖G b - G a‖ + ‖(2 * Real.pi * I) * (c * ∫ τ in a..b, G₂ τ)‖ := by
          rw [h1]; exact norm_sub_le _ _
      _ ≤ (X + X) + (2 * Real.pi) * ((lam + 1) * (2 * X)) := by
          gcongr
          · exact (norm_sub_le _ _).trans (add_le_add (hGn b (right_mem_Icc.2 h.le))
              (hGn a (left_mem_Icc.2 h.le)))
          · rw [norm_mul, h2, norm_mul, hcn]
            gcongr
      _ = _ := by ring
  have hfinal : ‖∫ τ in a..b, G τ‖ ≤ X * (4 * (lam + 2)) := by
    have h1 : (2 * Real.pi) * (3 / 4) * ‖∫ τ in a..b, G τ‖ ≤
        (2 * Real.pi) * (3 / 4) * (X * (4 * (lam + 2))) := by
      calc _ ≤ (2 * Real.pi) * u * ‖∫ τ in a..b, G τ‖ := by gcongr
        _ ≤ _ := hmain
        _ ≤ _ := by
          have h2 : 0 < X * Real.pi * lam := by positivity
          have h3 : X * 3 < X * Real.pi := by gcongr; exact Real.pi_gt_three
          linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have h1 : lineSymbol lam a b u = Complex.Gamma (lam + 1 : ℝ) * ∫ τ in a..b, G τ := by
    rw [lineSymbol, Real.fourierInv_eq', intervalIntegral.integral_of_le h.le,
      ← integral_indicator measurableSet_Ioc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Ioc a b
    · simp only [truncWeight, indicator_of_mem hτ, smul_eq_mul, RCLike.inner_apply, conj_trivial,
        laplaceWeight, G, E, hc]
      rw [mul_left_comm]
      congr 3
      push_cast
      ring_nf
    · simp [truncWeight, indicator_of_notMem hτ]
  rw [h1, norm_mul, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le,
    weightBound, mul_assoc]
  gcongr

/-! ### The three-dimensional symbol and kernel of a piece -/

private lemma integral_rexp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : R3 ↦ Real.exp (-c * ‖x‖ ^ 2)) ∧
      ∫ x : R3, Real.exp (-c * ‖x‖ ^ 2) = (Real.pi / c) ^ (3 / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3) hc
  rw [show (Module.finrank ℝ R3 / 2 : ℝ) = 3 / 2 by simp] at h
  refine ⟨?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  have : 0 < (Real.pi / c) ^ (3 / 2 : ℝ) := by positivity
  linarith

private lemma integrable_exp_one_sub : Integrable (fun ξ : R3 ↦ Real.exp (1 - ‖ξ‖ ^ 2)) := by
  refine ((integral_rexp_neg_mul_norm_sq one_pos).1.const_mul (Real.exp 1)).congr
    (Eventually.of_forall fun ξ ↦ ?_)
  simp only [← Real.exp_add]
  congr 1
  ring

/-- The three-dimensional symbol `e^u * lineSymbol λ a b u`, where `u = 1 - ‖ξ‖ ^ 2`. -/
private noncomputable def pieceSymbol (lam a b : ℝ) (ξ : R3) : ℂ :=
  cexp ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) * lineSymbol lam a b (1 - ‖ξ‖ ^ 2)

/-- The kernel: the inverse Fourier transform of `pieceSymbol λ a b`. -/
private noncomputable def pieceKernel (lam a b : ℝ) : R3 → ℂ := 𝓕⁻ (pieceSymbol lam a b)

private lemma continuous_pieceSymbol {lam : ℝ} (hl : 0 < lam) (a b : ℝ) :
    Continuous (pieceSymbol lam a b) := by
  have := (continuous_lineSymbol hl a b).comp (by fun_prop : Continuous fun ξ : R3 ↦ 1 - ‖ξ‖ ^ 2)
  exact (by fun_prop : Continuous fun ξ : R3 ↦ cexp ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ)).mul this

private lemma norm_pieceSymbol (lam a b : ℝ) (ξ : R3) :
    ‖pieceSymbol lam a b ξ‖ = Real.exp (1 - ‖ξ‖ ^ 2) * ‖lineSymbol lam a b (1 - ‖ξ‖ ^ 2)‖ := by
  rw [pieceSymbol, norm_mul, Complex.norm_exp, Complex.ofReal_re]

private lemma sq_eNorm_pieceSymbol (lam a b : ℝ) (ξ : R3) :
    ‖pieceSymbol lam a b ξ‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (2 * (1 - ‖ξ‖ ^ 2))) * ‖lineSymbol lam a b (1 - ‖ξ‖ ^ 2)‖ₑ ^ 2 := by
  rw [← ofReal_norm, norm_pieceSymbol, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow,
    ofReal_norm, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  norm_cast

private lemma IsPiece.integrable_pieceSymbol {R a b lam : ℝ} (h : IsPiece R a b)
    (hl : 0 < lam) : Integrable (pieceSymbol lam a b) := by
  refine (integrable_exp_one_sub.const_mul (weightBound lam R * R)).mono'
    (continuous_pieceSymbol hl a b).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_pieceSymbol, mul_comm]
  gcongr
  exact h.norm_lineSymbol_le hl _

private lemma pieceSymbol_eq_integral (lam a b : ℝ) (ξ : R3) :
    pieceSymbol lam a b ξ = ∫ τ, truncWeight lam a b τ *
      cexp (tauL 1 (2 * Real.pi * τ) * (1 - ‖ξ‖ ^ 2 : ℝ)) := by
  rw [pieceSymbol, lineSymbol, Real.fourierInv_eq', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (truncWeight lam a b τ), ← mul_assoc, ← Complex.exp_add, tauL_eq]
  congr 2
  push_cast
  ring

-- For `λ > 0` and all `a`, `b` and `x`, `pieceKernel λ a b x` is an integral of complex Gaussians
-- in `x`: the integral over `τ ∈ ℝ` of
-- `truncWeight λ a b τ * (e^s * ((π/s)^(3/2) * e^(-π² ‖x‖² / s)))`, where `s = 1 + 2πiτ`.
private lemma pieceKernel_eq_integral {lam : ℝ} (hl : 0 < lam) (a b : ℝ) (x : R3) :
    pieceKernel lam a b x = ∫ τ, truncWeight lam a b τ * (cexp (tauL 1 (2 * Real.pi * τ)) *
      ((Real.pi / tauL 1 (2 * Real.pi * τ)) ^ (Module.finrank ℝ R3 / 2 : ℂ) *
        cexp (-Real.pi ^ 2 * ‖x‖ ^ 2 / tauL 1 (2 * Real.pi * τ)))) := by
  let Φ : R3 → ℝ → ℂ := fun ξ τ ↦ cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) *
    (truncWeight lam a b τ * cexp (tauL 1 (2 * Real.pi * τ) * (1 - ‖ξ‖ ^ 2 : ℝ)))
  have hΦm : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod volume) := by
    have h1 : Continuous fun q : R3 × ℝ ↦ cexp (↑(2 * Real.pi * ⟪q.1, x⟫) * I) := by fun_prop
    have h2 : Continuous fun q : R3 × ℝ ↦
        cexp (tauL 1 (2 * Real.pi * q.2) * (1 - ‖q.1‖ ^ 2 : ℝ)) := by
      have := continuous_tauL 1
      fun_prop
    have h3 : AEStronglyMeasurable (fun q : R3 × ℝ ↦ truncWeight lam a b q.2)
        (volume.prod volume) := (integrable_truncWeight hl a b).1.comp_snd
    exact h1.aestronglyMeasurable.mul (h3.mul h2.aestronglyMeasurable)
  have hΦ : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine (integrable_exp_one_sub.mul_prod (integrable_truncWeight hl a b).norm).mono' hΦm
      (Eventually.of_forall fun q ↦ le_of_eq ?_)
    have h1 : ‖cexp (tauL 1 (2 * Real.pi * q.2) * ((1 - ‖q.1‖ ^ 2 : ℝ) : ℂ))‖ =
        Real.exp (1 - ‖q.1‖ ^ 2) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, tauL_re, one_mul]
    simp only [Function.uncurry, Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h1, mul_comm]
  have h1 : pieceKernel lam a b x = ∫ ξ, ∫ τ, Φ ξ τ := by
    rw [pieceKernel, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Φ, smul_eq_mul, pieceSymbol_eq_integral, integral_const_mul]
  rw [h1, integral_integral_swap hΦ]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  have h2 := fourier_gaussian_innerProductSpace (V := R3)
    (by simp : 0 < (tauL 1 (2 * Real.pi * τ)).re) (-x)
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq', norm_neg] at h2
  simp only
  rw [← h2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [Φ, smul_eq_mul]
  have h3 : cexp (tauL 1 (2 * Real.pi * τ) * (1 - ‖ξ‖ ^ 2 : ℝ)) =
      cexp (tauL 1 (2 * Real.pi * τ)) * cexp (-tauL 1 (2 * Real.pi * τ) * ‖ξ‖ ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h3]
  ring

-- If `IsPiece R a b` and `λ > 0`, then
-- `‖pieceKernel λ a b x‖ ≤ weightBound λ R * R * (8e * e^(-‖x‖² / (16 R²)))` for all `x`.
private lemma IsPiece.norm_pieceKernel_le {R a b lam : ℝ} (h : IsPiece R a b) (hl : 0 < lam)
    (x : R3) : ‖pieceKernel lam a b x‖ ≤ weightBound lam R * R *
      (Real.exp 1 * 8 * Real.exp (-‖x‖ ^ 2 / (16 * R ^ 2))) := by
  have hR := h.pos
  have hc := weightBound_pos hl hR
  set d := Real.exp 1 * 8 * Real.exp (-‖x‖ ^ 2 / (16 * R ^ 2)) with hd
  rw [pieceKernel_eq_integral hl]
  have hb : ∀ τ, ‖truncWeight lam a b τ * (cexp (tauL 1 (2 * Real.pi * τ)) *
      ((Real.pi / tauL 1 (2 * Real.pi * τ)) ^ (Module.finrank ℝ R3 / 2 : ℂ) *
        cexp (-Real.pi ^ 2 * ‖x‖ ^ 2 / tauL 1 (2 * Real.pi * τ))))‖ ≤
      (Ioc a b).indicator (fun _ ↦ weightBound lam R * d) τ := by
    intro τ
    by_cases hτ : τ ∈ Ioc a b
    · have h1 := h.norm_truncWeight_le hl τ
      simp only [indicator_of_mem hτ] at h1 ⊢
      rw [norm_mul]
      refine mul_le_mul h1 ?_ (norm_nonneg _) hc.le
      set s := tauL 1 (2 * Real.pi * τ) with hs
      have hs1 : 1 ≤ ‖s‖ := by simpa using le_norm_tauL 1 (2 * Real.pi * τ)
      have hsre : s.re = 1 := by simp [hs]
      have hsR : ‖s‖ ≤ 4 * Real.pi * R := by
        refine (norm_tauL_le τ).trans ?_
        have := h.hi τ (Ioc_subset_Icc_self hτ)
        nlinarith [Real.pi_pos]
      rw [norm_mul, norm_mul, hd, mul_assoc, Complex.norm_exp, hsre]
      have e1 : ‖((Real.pi : ℂ) / s) ^ (Module.finrank ℝ R3 / 2 : ℂ)‖ ≤ 8 := by
        rw [show (Module.finrank ℝ R3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by simp, Complex.norm_cpow_real,
          norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        calc (Real.pi / ‖s‖) ^ (3 / 2 : ℝ) ≤ 4 ^ (3 / 2 : ℝ) := by
              gcongr
              rw [div_le_iff₀ (by linarith)]
              nlinarith [Real.pi_le_four]
          _ = 8 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
      have e2 : ‖cexp (-Real.pi ^ 2 * ‖x‖ ^ 2 / s)‖ ≤ Real.exp (-‖x‖ ^ 2 / (16 * R ^ 2)) := by
        rw [Complex.norm_exp]
        gcongr
        have e3 : (-(Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / s) =
            ((-Real.pi ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) / s := by push_cast; ring
        have e4 : 0 < ‖s‖ ^ 2 := by positivity
        rw [e3, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hsre,
          Complex.normSq_eq_norm_sq, mul_one, zero_mul, zero_div, add_zero, neg_mul, neg_div,
          neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) e4]
        calc ‖x‖ ^ 2 * ‖s‖ ^ 2 ≤ ‖x‖ ^ 2 * (4 * Real.pi * R) ^ 2 := by gcongr
          _ = _ := by ring
      gcongr
    · simp [truncWeight, indicator_of_notMem hτ]
  refine (norm_integral_le_of_norm_le
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)))
    (Eventually.of_forall hb)).trans ?_
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Real.volume_real_Ioc_of_le h.le]
  have hd0 : 0 < d := by positivity
  calc (b - a) * (weightBound lam R * d) ≤ R * (weightBound lam R * d) := by
        gcongr; exact h.len
    _ = _ := by ring

private lemma IsPiece.integrable_pieceKernel {R a b lam : ℝ} (h : IsPiece R a b)
    (hl : 0 < lam) : Integrable (pieceKernel lam a b) := by
  have hR := h.pos
  refine (((integral_rexp_neg_mul_norm_sq (c := 1 / (16 * R ^ 2)) (by positivity)).1).const_mul
    (weightBound lam R * R * (Real.exp 1 * 8))).mono'
    (continuous_fourierInv (h.integrable_pieceSymbol hl)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  refine (h.norm_pieceKernel_le hl x).trans (le_of_eq ?_)
  rw [mul_assoc _ (Real.exp 1 * 8) _]
  congr 3
  ring

private lemma pieceKernel_neg (lam a b : ℝ) (x : R3) :
    pieceKernel lam a b (-x) = pieceKernel lam a b x := by
  have h1 : (fun ξ ↦ pieceSymbol lam a b (-ξ)) = pieceSymbol lam a b := by
    ext ξ; simp [pieceSymbol]
  rw [pieceKernel, Real.fourierInv_eq_fourier_neg, neg_neg]
  conv_rhs => rw [← h1]
  rw [Real.fourierInv_eq_fourier_comp_neg]
  simp

/-- `weightBound λ R * R * 8e * e^(-ρ² / (32 R²)) * (32 π R²)^(3/2)`. For `λ > 0`, `ρ > 0` and
`IsPiece R a b` it bounds the integral of `‖pieceKernel λ a b‖` outside the ball of radius `ρ` about
`0` (`IsPiece.lintegral_pieceKernel_tail`). -/
private noncomputable def tailBound (lam R ρ : ℝ) : ℝ :=
  weightBound lam R * R * (Real.exp 1 * 8) * Real.exp (-ρ ^ 2 / (32 * R ^ 2)) *
    (Real.pi * (32 * R ^ 2)) ^ (3 / 2 : ℝ)

private lemma IsPiece.lintegral_pieceKernel_tail {R a b lam : ℝ} (h : IsPiece R a b)
    (hl : 0 < lam) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ x in (Metric.ball (0 : R3) ρ)ᶜ, ‖pieceKernel lam a b x‖ₑ ≤
      ENNReal.ofReal (tailBound lam R ρ) := by
  have hR := h.pos
  have hc := weightBound_pos hl hR
  obtain ⟨hi, he⟩ := integral_rexp_neg_mul_norm_sq (c := 1 / (32 * R ^ 2)) (by positivity)
  set C := weightBound lam R * R * (Real.exp 1 * 8) * Real.exp (-ρ ^ 2 / (32 * R ^ 2)) with hC
  have hC0 : 0 < C := by positivity
  calc ∫⁻ x in (Metric.ball (0 : R3) ρ)ᶜ, ‖pieceKernel lam a b x‖ₑ
      ≤ ∫⁻ x in (Metric.ball (0 : R3) ρ)ᶜ,
          ENNReal.ofReal (C * Real.exp (-(1 / (32 * R ^ 2)) * ‖x‖ ^ 2)) := by
        refine setLIntegral_mono' measurableSet_ball.compl fun x hx ↦ ?_
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        refine (h.norm_pieceKernel_le hl x).trans ?_
        have hx' : ρ ≤ ‖x‖ := by simpa using hx
        have h1 : Real.exp (-‖x‖ ^ 2 / (16 * R ^ 2)) ≤
            Real.exp (-ρ ^ 2 / (32 * R ^ 2)) * Real.exp (-(1 / (32 * R ^ 2)) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]
          gcongr
          have h2 : ρ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
          have h3 : -‖x‖ ^ 2 / (16 * R ^ 2) =
              -‖x‖ ^ 2 / (32 * R ^ 2) + -(1 / (32 * R ^ 2)) * ‖x‖ ^ 2 := by
            field_simp
            ring
          rw [h3]
          gcongr
        calc _ ≤ weightBound lam R * R * (Real.exp 1 * 8 *
              (Real.exp (-ρ ^ 2 / (32 * R ^ 2)) *
                Real.exp (-(1 / (32 * R ^ 2)) * ‖x‖ ^ 2))) := by gcongr
          _ = _ := by rw [hC]; ring
    _ ≤ ∫⁻ x : R3, ENNReal.ofReal (C * Real.exp (-(1 / (32 * R ^ 2)) * ‖x‖ ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x : R3, C * Real.exp (-(1 / (32 * R ^ 2)) * ‖x‖ ^ 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul C)
          (Eventually.of_forall fun x ↦ by positivity)]
    _ = _ := by
        rw [integral_const_mul, he, tailBound]
        congr 3
        field_simp

/-- The constant `π e² √(π/2)` in `IsPiece.lintegral_pieceSymbol_sq_le`. -/
private noncomputable def radialConst : ℝ := Real.pi * (Real.exp 2 * √(Real.pi / 2))

private lemma radialConst_pos : 0 < radialConst := by unfold radialConst; positivity

-- If `IsPiece R a b` and `λ > 0`, then the integral over `ξ ∈ ℝ³` of `‖pieceSymbol λ a b ξ‖ ^ 2` is
-- at most `(√radialConst * (weightBound λ R * √R)) ^ 2`.
private lemma IsPiece.lintegral_pieceSymbol_sq_le {R a b lam : ℝ} (h : IsPiece R a b)
    (hl : 0 < lam) :
    ∫⁻ ξ, ‖pieceSymbol lam a b ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (√radialConst * (weightBound lam R * √R)) ^ 2 := by
  have hX := weightBound_pos hl h.pos
  have hpc := (continuous_lineSymbol hl a b).measurable
  set P := ∫⁻ u, ‖lineSymbol lam a b u‖ₑ ^ 2 with hP
  have hm : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (2 * (1 - q.2))) * ‖lineSymbol lam a b (1 - q.2)‖ₑ ^ 2 := by
    fun_prop
  have hmeas : ∀ c : ℝ, Measurable fun t : ℝ ↦ ‖lineSymbol lam a b (1 - (c + t))‖ₑ ^ 2 := by
    intro c
    fun_prop
  have hshift : ∀ c : ℝ, ∫⁻ t : ℝ, ‖lineSymbol lam a b (1 - (c + t))‖ₑ ^ 2 = P := by
    intro c
    have e : ∀ t : ℝ, 1 - (c + t) = (1 - c) - t := by intro t; ring
    simp_rw [e]
    exact lintegral_sub_left_eq_self (fun t ↦ ‖lineSymbol lam a b t‖ₑ ^ 2) (1 - c)
  suffices hP' : ∫⁻ ξ, ‖pieceSymbol lam a b ξ‖ₑ ^ 2 ≤ ENNReal.ofReal radialConst * P by
    refine hP'.trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow (√radialConst),
      Real.sq_sqrt radialConst_pos.le, ENNReal.ofReal_mul radialConst_pos.le]
    gcongr
    exact h.lintegral_lineSymbol_sq_le hl
  simp_rw [sq_eNorm_pieceSymbol]
  rw [lintegral_coord_norm_sq (Φ := fun q : ℝ × ℝ ↦
    ENNReal.ofReal (Real.exp (2 * (1 - q.2))) * ‖lineSymbol lam a b (1 - q.2)‖ₑ ^ 2) hm,
    radialConst, ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc]
  gcongr
  calc ∫⁻ h : ℝ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (2 * (1 - (h ^ 2 + t)))) *
        ‖lineSymbol lam a b (1 - (h ^ 2 + t))‖ₑ ^ 2
      ≤ ∫⁻ h : ℝ, ENNReal.ofReal (Real.exp 2 * Real.exp (-2 * h ^ 2)) * P := by
        refine lintegral_mono fun h ↦ ?_
        calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp 2 * Real.exp (-2 * h ^ 2)) *
              ‖lineSymbol lam a b (1 - (h ^ 2 + t))‖ₑ ^ 2 := by
              refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
              have ht' : (0 : ℝ) < t := ht
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith)
          _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp 2 * Real.exp (-2 * h ^ 2)) *
              ‖lineSymbol lam a b (1 - (h ^ 2 + t))‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (Real.exp 2 * Real.exp (-2 * h ^ 2)) *
              ∫⁻ t : ℝ, ‖lineSymbol lam a b (1 - (h ^ 2 + t))‖ₑ ^ 2 :=
              lintegral_const_mul _ (hmeas (h ^ 2))
          _ = ENNReal.ofReal (Real.exp 2 * Real.exp (-2 * h ^ 2)) * P := by rw [hshift]
    _ = (∫⁻ h : ℝ, ENNReal.ofReal (Real.exp 2 * Real.exp (-2 * h ^ 2))) * P := by
        rw [lintegral_mul_const _ (by fun_prop)]
    _ = _ := by
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq two_pos).const_mul _)
          (Eventually.of_forall fun x ↦ by positivity), integral_const_mul, integral_gaussian]

/-- `(12e + 4e (λ + 2) + √radialConst) * (weightBound λ R * √R)`. For `λ > 0`, `IsPiece R a b` and
`4 ≤ q < ∞`, convolution with `pieceKernel λ a b` maps `g ∈ L¹ ∩ L²` to a function whose `Lᑫ` norm
is at most this number times `‖g‖_2` (`IsPiece.eLpNorm_conv_pieceKernel_le`). -/
private noncomputable def l2Bound (lam R : ℝ) : ℝ :=
  (12 * Real.exp 1 + Real.exp 1 * (4 * (lam + 2)) + √radialConst) * (weightBound lam R * √R)

private lemma l2Bound_pos {lam R : ℝ} (hl : 0 < lam) (hR : 0 < R) : 0 < l2Bound lam R := by
  have := weightBound_pos hl hR
  unfold l2Bound
  positivity

-- If `IsPiece R a b`, `λ > 0`, `g ∈ L¹ ∩ L²` and `4 ≤ q < ∞`, then
-- `‖conv g (pieceKernel λ a b)‖_q ≤ l2Bound λ R * ‖g‖_2`.
private lemma IsPiece.eLpNorm_conv_pieceKernel_le {R a b lam : ℝ} (h : IsPiece R a b)
    (hl : 0 < lam) {g : R3 → ℂ} (hg : Integrable g) (hg2 : MemLp g 2) {q : ℝ} (hq : 4 ≤ q) :
    eLpNorm (conv g (pieceKernel lam a b)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (l2Bound lam R) * eLpNorm g 2 volume := by
  have hR := h.pos
  set X := weightBound lam R with hX
  have hX0 : 0 < X := weightBound_pos hl hR
  have hP := h.lintegral_lineSymbol_sq_le hl
  have hR1 : 1 ≤ √R := by rw [Real.one_le_sqrt]; exact h.one_le
  have hpm := (continuous_lineSymbol hl a b).measurable
  let F : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp 1 ^ 2) * ‖lineSymbol lam a b (1 - w)‖ₑ ^ 2
  have hF : Measurable F := by fun_prop
  have hFi : ∫⁻ w, F w ≤ ENNReal.ofReal ((Real.exp 1 * (X * √R)) ^ 2) := by
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_sub_left_eq_self (fun t ↦ ‖lineSymbol lam a b t‖ₑ ^ 2) 1, mul_pow,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
  have hFi' : (∫⁻ w, F w) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.exp 1 * (X * √R)) := by
    calc _ ≤ ENNReal.ofReal ((Real.exp 1 * (X * √R)) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (by positivity)]
  have hgc := continuous_fourier hg
  have hgF : MemLp (𝓕 g) 2 := by
    change eLpNorm (𝓕 g) 2 volume < ∞
    rw [eLpNorm_fourier hg hg2]
    exact hg2
  have hmh : Integrable fun η ↦ pieceSymbol lam a b η * 𝓕 g η :=
    (h.integrable_pieceSymbol hl).mul_bdd (c := ∫ v, ‖g v‖) hgc.aestronglyMeasurable
      (Eventually.of_forall fun η ↦ Real.norm_fourier_le_integral_norm _ _)
  have key := eLpNorm_multiplier_le (F := F) hF (hFi.trans_lt ENNReal.ofReal_lt_top).ne
    (m := pieceSymbol lam a b) (h := 𝓕 g) (continuous_pieceSymbol hl a b).measurable
    hgc.measurable hgF hmh
    (fun η ↦ by
      rw [sq_eNorm_pieceSymbol]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [sq_nonneg ‖η‖])
    (L := ENNReal.ofReal (Real.exp 1 * (X * (4 * (lam + 2))))) ENNReal.ofReal_ne_top
    (fun η hη ↦ by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_pieceSymbol]
      have h1 : ‖η‖ ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
      have h2 := h.norm_lineSymbol_le_of_ge hl (u := 1 - ‖η‖ ^ 2) (by linarith)
      gcongr
      nlinarith [sq_nonneg ‖η‖])
    (h.lintegral_pieceSymbol_sq_le hl) hq
  rw [pieceKernel, conv_fourierInv (h.integrable_pieceSymbol hl) hg, eLpNorm_fourierInv hmh]
  refine key.trans ?_
  rw [eLpNorm_fourier hg hg2]
  gcongr
  calc 12 * (∫⁻ y, F y) ^ (1 / 2 : ℝ) + ENNReal.ofReal (Real.exp 1 * (X * (4 * (lam + 2)))) +
        ENNReal.ofReal (√radialConst * (X * √R))
      ≤ ENNReal.ofReal 12 * ENNReal.ofReal (Real.exp 1 * (X * √R)) +
          ENNReal.ofReal (Real.exp 1 * (X * √R * (4 * (lam + 2)))) +
        ENNReal.ofReal (√radialConst * (X * √R)) := by
        gcongr
        · norm_num
        · nlinarith
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), l2Bound]
        congr 1
        ring

/-! ### Duality and the `Lᵖ` bound of a piece -/

private lemma memLp_of_ball_support {g : R3 → ℂ} (hg : Measurable g)
    (hb : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) {z : R3} {r : ℝ} (hs : ∀ x, x ∉ Metric.ball z r → g x = 0)
    (p : ℝ≥0∞) : MemLp g p := by
  obtain ⟨M, hM⟩ := hb
  have h1 : MemLp ((Metric.ball z r).indicator (fun _ ↦ M)) p (volume : Measure R3) :=
    memLp_indicator_const p measurableSet_ball.nullMeasurableSet _
      (Or.inr measure_ball_lt_top.ne)
  refine h1.mono' hg.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball z r
  · rw [indicator_of_mem hx]; exact hM x
  · rw [indicator_of_notMem hx, hs x hx, norm_zero]

private lemma eLpNorm_le_of_ball_support {g : R3 → ℂ} (hg : AEStronglyMeasurable g) {z : R3}
    {r : ℝ} (hs : ∀ x, x ∉ Metric.ball z r → g x = 0) {p q : ℝ≥0∞} (hpq : p ≤ q) :
    eLpNorm g p volume ≤ eLpNorm g q volume *
      volume (Metric.ball (0 : R3) r) ^ (1 / p.toReal - 1 / q.toReal) := by
  have h1 : ∀ s, eLpNorm g s (volume.restrict (Metric.ball z r)) = eLpNorm g s volume :=
    fun s ↦ eLpNorm_restrict_eq_of_support_subset hg fun x hx ↦ by
      by_contra h; exact hx (hs x h)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hg.restrict (s := Metric.ball z r))
  rwa [h1, h1, Measure.restrict_apply_univ, Measure.addHaar_ball_center] at h

private lemma integral_conv_mul {f K φ : R3 → ℂ} (hf : Integrable f) (hK : Integrable K)
    (hKe : ∀ x, K (-x) = K x) (hφ : AEStronglyMeasurable φ) {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) :
    ∫ x, conv f K x * φ x = ∫ y, f y * conv φ K y := by
  have h1 : Integrable (Function.uncurry fun x y : R3 ↦ f y * K (x - y) * φ x)
      (volume.prod volume) :=
    (hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK).mul_bdd hφ.comp_fst
      (Eventually.of_forall fun q ↦ hM q.1)
  calc ∫ x, conv f K x * φ x = ∫ x, ∫ y, f y * K (x - y) * φ x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [conv_apply, integral_mul_const]
    _ = ∫ y, ∫ x, f y * K (x - y) * φ x := integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [conv_apply, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [← hKe (x - y), neg_sub]
        ring

-- Let `K` be integrable and even, and let `p` and `q` be Hölder conjugate real exponents. If
-- `‖conv g K‖_q ≤ A * ‖g‖_2` for all `g ∈ L¹ ∩ L²`, then `‖conv g K‖_2 ≤ A * ‖g‖_p` for all bounded
-- `g ∈ L¹ ∩ L²`.
private lemma eLpNorm_two_conv_le {K : R3 → ℂ} (hK : Integrable K) (hKe : ∀ x, K (-x) = K x)
    {p q : ℝ} (hpq : p.HolderConjugate q) {A : ℝ≥0∞}
    (hA : ∀ g : R3 → ℂ, Integrable g → MemLp g 2 →
      eLpNorm (conv g K) (ENNReal.ofReal q) volume ≤ A * eLpNorm g 2 volume)
    {g : R3 → ℂ} (hg : Integrable g) (hg2 : MemLp g 2) (hgb : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) :
    eLpNorm (conv g K) 2 volume ≤ A * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM⟩ := hgb
  set h := conv g K with hh
  have hh1 : Integrable h := hg.integrable_convolution _ hK
  have hK1 : ∫⁻ x, ‖K x‖ₑ < ∞ := hK.2
  have hh2 : MemLp h 2 := by
    have := eLpNorm_conv_le (p := 2) hg.1 hK.1 (by norm_num)
    simp only [ENNReal.ofReal_ofNat] at this
    exact this.trans_lt (ENNReal.mul_lt_top hg2 hK1)
  have hhb : ∀ x, ‖h x‖ ≤ M * ∫ y, ‖K y‖ := by
    intro x
    rw [hh, conv_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul, ← integral_sub_left_eq_self (fun y ↦ M * ‖K y‖) volume x]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _)
      ((hK.norm.const_mul M).comp_sub_left x) (Eventually.of_forall fun y ↦ ?_)
    simp only [norm_mul]
    gcongr
    exact hM y
  let φ : R3 → ℂ := fun x ↦ conj (h x)
  have hφm : AEStronglyMeasurable φ := Complex.continuous_conj.comp_aestronglyMeasurable hh1.1
  have hφn : ∀ x, ‖φ x‖ = ‖h x‖ := fun x ↦ RCLike.norm_conj _
  have hφ1 : Integrable φ := hh1.norm.mono' hφm (Eventually.of_forall fun x ↦ (hφn x).le)
  have hφe : eLpNorm φ 2 volume = eLpNorm h 2 volume :=
    eLpNorm_congr_norm_ae hφm hh1.1 (Eventually.of_forall hφn)
  have hφ2 : MemLp φ 2 := by change eLpNorm φ 2 volume < ∞; rw [hφe]; exact hh2
  have key := integral_conv_mul hg hK hKe hφm (M := M * ∫ y, ‖K y‖)
    (fun x ↦ by rw [hφn]; exact hhb x)
  have h3 : ∫⁻ x, ‖h x‖ₑ ^ 2 = ‖∫ x, h x * φ x‖ₑ := by
    have h4 : ∀ x, h x * φ x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simp only [φ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h5 : Integrable fun x ↦ ‖h x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hh1.1).1 hh2
    simp_rw [h4]
    rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x ↦ by positivity), ofReal_integral_eq_lintegral_ofReal h5
      (Eventually.of_forall fun x ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h6 : eLpNorm h 2 volume ^ 2 ≤
      eLpNorm h 2 volume * (A * eLpNorm g (ENNReal.ofReal p) volume) := by
    rw [sq_eLpNorm_two hh1.1, h3, key]
    calc ‖∫ y, g y * conv φ K y‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ * ‖conv φ K y‖ₑ := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          simp only [eNorm_mul]
      _ ≤ (∫⁻ y, ‖g y‖ₑ ^ p) ^ (1 / p) * (∫⁻ y, ‖conv φ K y‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hg.1.eNorm
            (aestronglyMeasurable_conv hφm hK.1).eNorm
      _ = eLpNorm g (ENNReal.ofReal p) volume * eLpNorm (conv φ K) (ENNReal.ofReal q) volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hpq.pos)
              ENNReal.ofReal_ne_top hg.1,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hpq.symm.pos)
              ENNReal.ofReal_ne_top (aestronglyMeasurable_conv hφm hK.1),
            ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg]
      _ ≤ eLpNorm g (ENNReal.ofReal p) volume * (A * eLpNorm φ 2 volume) := by
          gcongr
          exact hA φ hφ1 hφ2
      _ = _ := by rw [hφe]; ring
  by_cases h0 : eLpNorm h 2 volume = 0
  · rw [h0]; exact zero_le
  · rw [sq] at h6
    exact (ENNReal.mul_le_mul_iff_right h0 hh2.ne).1 h6

private lemma exists_rpow_mul_exp_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    R ^ (4 : ℝ) * Real.exp (-(R ^ (1 + ε)) ^ 2 / (32 * R ^ 2)) ≤ C * R ^ (-1 : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (5 / (2 * ε))
  refine ⟨32 ^ n * n.factorial, by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : (R ^ (1 + ε)) ^ 2 / (32 * R ^ 2) = R ^ (2 * ε) / 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
      show (1 + ε) * ((2 : ℕ) : ℝ) = 2 * ε + (2 : ℕ) by push_cast; ring, Real.rpow_add hR0,
      Real.rpow_natCast]
    field_simp
  have h2 := Real.pow_div_factorial_le_exp (R ^ (2 * ε) / 32) (by positivity) n
  have h3 : R ^ (5 : ℝ) ≤ (R ^ (2 * ε)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    apply Real.rpow_le_rpow_of_exponent_le hR
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  rw [neg_div, h1, Real.exp_neg, show (4 : ℝ) = 5 + (-1) by norm_num, Real.rpow_add hR0]
  have h4 : R ^ (5 : ℝ) ≤ 32 ^ n * n.factorial * Real.exp (R ^ (2 * ε) / 32) := by
    calc R ^ (5 : ℝ) ≤ (R ^ (2 * ε)) ^ n := h3
      _ = 32 ^ n * n.factorial * ((R ^ (2 * ε) / 32) ^ n / n.factorial) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := by gcongr
  have h5 : R ^ (5 : ℝ) * (Real.exp (R ^ (2 * ε) / 32))⁻¹ ≤ 32 ^ n * n.factorial := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h4
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h5 (by positivity)

private lemma weightBound_eq (lam : ℝ) {R : ℝ} (hR : 0 < R) :
    weightBound lam R = Real.Gamma (lam + 1) * 2 ^ (lam + 1) * R ^ (-(lam + 1)) := by
  rw [weightBound, Real.div_rpow hR.le (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (lam + 1), div_inv_eq_mul]
  ring

-- Let `λ > 0`, `0 ≤ S ≤ 1/2` and `3S < λ + 1/2`. Then there are `C, δ, ε > 0` such that for all
-- `R ≥ 1` both `l2Bound λ R * v^S`, where `v` is the volume of a ball of radius `2R^(1+ε)` in `ℝ³`,
-- and `tailBound λ R (R^(1+ε))` are at most `C R^(-δ)`.
private lemma exists_scale_bound {lam S : ℝ} (hl : 0 < lam) (hS0 : 0 ≤ S) (hS : S ≤ 1 / 2)
    (hη : 0 < lam + 1 / 2 - 3 * S) :
    ∃ C δ ε : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε ∧ ∀ R : ℝ, 1 ≤ R →
      ENNReal.ofReal (l2Bound lam R) * volume (Metric.ball (0 : R3) (2 * R ^ (1 + ε))) ^ S ≤
          ENNReal.ofReal (C * R ^ (-δ)) ∧
        ENNReal.ofReal (tailBound lam R (R ^ (1 + ε))) ≤ ENNReal.ofReal (C * R ^ (-δ)) := by
  set η := lam + 1 / 2 - 3 * S with hηd
  have hG : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨C₁, hC₁, hE⟩ := exists_rpow_mul_exp_le (ε := η / 3) (by positivity)
  set c₁ := (12 * Real.exp 1 + Real.exp 1 * (4 * (lam + 2)) + √radialConst) *
    (Real.Gamma (lam + 1) * 2 ^ (lam + 1)) * (8 * (Real.pi * 4 / 3)) ^ S with hc₁
  set c₂ := Real.Gamma (lam + 1) * 2 ^ (lam + 1) * (Real.exp 1 * 8) *
    (Real.pi * 32) ^ (3 / 2 : ℝ) * C₁ with hc₂
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨max c₁ c₂, min (η / 2) 1, η / 3, by positivity, by positivity, by positivity,
    fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  constructor
  · rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hS0,
      ← ENNReal.ofReal_mul (l2Bound_pos hl hR0).le]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ((2 * R ^ (1 + η / 3)) ^ 3 * (Real.pi * 4 / 3)) ^ S =
        (8 * (Real.pi * 4 / 3)) ^ S * R ^ ((1 + η / 3) * (3 * S)) := by
      have h2 : (2 * R ^ (1 + η / 3)) ^ 3 * (Real.pi * 4 / 3) =
          (8 * (Real.pi * 4 / 3)) * (R ^ (1 + η / 3)) ^ 3 := by ring
      rw [h2, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2
    rw [h1, l2Bound, weightBound_eq lam hR0, Real.sqrt_eq_rpow R]
    calc _ = c₁ * (R ^ (-(lam + 1)) * R ^ (1 / 2 : ℝ) * R ^ ((1 + η / 3) * (3 * S))) := by
          rw [hc₁]; ring
      _ = c₁ * R ^ (-(lam + 1) + 1 / 2 + (1 + η / 3) * (3 * S)) := by
          rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
      _ ≤ max c₁ c₂ * R ^ (-min (η / 2) 1) := by
          gcongr
          · exact le_max_left _ _
          · have h3 : min (η / 2) 1 ≤ η / 2 := min_le_left _ _
            have h4 : η * S ≤ η * (1 / 2) := by gcongr
            have h5 : -(lam + 1) + 1 / 2 + (1 + η / 3) * (3 * S) = -η + η * S := by
              rw [hηd]; ring
            linarith
  · apply ENNReal.ofReal_le_ofReal
    have h1 : (Real.pi * (32 * R ^ 2)) ^ (3 / 2 : ℝ) =
        (Real.pi * 32) ^ (3 / 2 : ℝ) * R ^ (3 : ℝ) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hR0.le]
      norm_num
    have h2 : R ^ (-(lam + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hR; linarith
    have h3 : R * R ^ (3 : ℝ) = R ^ (4 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hR0]; norm_num
    rw [tailBound, h1, weightBound_eq lam hR0]
    calc _ = Real.Gamma (lam + 1) * 2 ^ (lam + 1) * (Real.exp 1 * 8) *
          (Real.pi * 32) ^ (3 / 2 : ℝ) * (R ^ (4 : ℝ) *
            Real.exp (-(R ^ (1 + η / 3)) ^ 2 / (32 * R ^ 2))) * R ^ (-(lam + 1)) := by
          rw [← h3]; ring
      _ ≤ Real.Gamma (lam + 1) * 2 ^ (lam + 1) * (Real.exp 1 * 8) *
          (Real.pi * 32) ^ (3 / 2 : ℝ) * (C₁ * R ^ (-1 : ℝ)) * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hE R hR) (by positivity)) h2
            (by positivity) (by positivity)
      _ = c₂ * R ^ (-1 : ℝ) := by rw [hc₂]; ring
      _ ≤ max c₁ c₂ * R ^ (-min (η / 2) 1) := by
          gcongr
          · exact le_max_right _ _
          · exact min_le_right _ _

/-- `PieceBound λ p C δ`: for all `R`, `a` and `b` with `IsPiece R a b` and all bounded measurable
`f : ℝ³ → ℂ`, `‖conv f (pieceKernel λ a b)‖_p ≤ C R^(-δ) * ‖f‖_p`. Here `p` and `C R^(-δ)` are read
through `ENNReal.ofReal`, so negative values count as `0`. -/
private def PieceBound (lam p C δ : ℝ) : Prop :=
  ∀ R a b : ℝ, IsPiece R a b → ∀ f : R3 → ℂ, Measurable f → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
    eLpNorm (conv f (pieceKernel lam a b)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * R ^ (-δ)) * eLpNorm f (ENNReal.ofReal p) volume

private lemma pieceBound_of_local {lam p S : ℝ} (hl : 0 < lam) (hp : 1 ≤ p) (hS0 : 0 ≤ S)
    (hS : S ≤ 1 / 2) (hη : 0 < lam + 1 / 2 - 3 * S)
    (hloc : ∀ R a b : ℝ, IsPiece R a b → ∀ (z : R3) (r : ℝ), 0 < r → ∀ g : R3 → ℂ, Measurable g →
      (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) → (∀ x, x ∉ Metric.ball z (2 * r) → g x = 0) →
      eLpNorm ((Metric.ball z r).indicator (conv g (pieceKernel lam a b)))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (l2Bound lam R) * volume (Metric.ball (0 : R3) (2 * r)) ^ S *
          eLpNorm g (ENNReal.ofReal p) volume) :
    ∃ C δ : ℝ, 0 < δ ∧ PieceBound lam p C δ := by
  obtain ⟨C, δ, ε, hC, hδ, hε, hb⟩ := exists_scale_bound hl hS0 hS hη
  refine ⟨17 * C, δ, hδ, fun R a b h f hf hfb ↦ ?_⟩
  have hR0 := h.pos
  obtain ⟨hb1, hb2⟩ := hb R h.one_le
  have hr : 0 < R ^ (1 + ε) := by positivity
  refine (eLpNorm_conv_le_of_local (h.integrable_pieceKernel hl) hr hp
    ((h.lintegral_pieceKernel_tail hl hr).trans hb2) (fun z g hg hgb hgs ↦
      (hloc R a b h z _ hr g hg hgb hgs).trans (mul_le_mul' hb1 le_rfl)) hf hfb).trans
    (le_of_eq ?_)
  congr 1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma exists_pieceBound_high {lam p : ℝ} (hl : 0 < lam) (hp : 4 ≤ p)
    (hc : 3 * (1 / 2 - 1 / p) - 1 / 2 < lam) : ∃ C δ : ℝ, 0 < δ ∧ PieceBound lam p C δ := by
  have hp0 : 0 < p := by linarith
  have hS0 : 0 ≤ 1 / 2 - 1 / p := by
    rw [sub_nonneg]; gcongr; linarith
  refine pieceBound_of_local hl (by linarith) hS0 (by linarith [show 0 < 1 / p by positivity])
    (by linarith) fun R a b h z r hr g hg hgb hgs ↦ ?_
  have hg2 := memLp_of_ball_support hg hgb hgs 2
  refine (eLpNorm_indicator_le _ measurableSet_ball.nullMeasurableSet).trans
    ((h.eLpNorm_conv_pieceKernel_le hl
      (memLp_one_iff_integrable.1 (memLp_of_ball_support hg hgb hgs 1)) hg2 hp).trans ?_)
  have h2 := eLpNorm_le_of_ball_support hg.aestronglyMeasurable hgs (p := 2)
    (q := ENNReal.ofReal p) (by
      rw [ENNReal.le_ofReal_iff_toReal_le (by norm_num) hp0.le]; norm_num; linarith)
  rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat] at h2
  rw [mul_assoc, mul_comm (_ ^ _)]
  gcongr

private lemma exists_pieceBound_low {lam p : ℝ} (hl : 0 < lam) (hp1 : 1 < p) (hp : p ≤ 4 / 3)
    (hc : 3 * (1 / p - 1 / 2) - 1 / 2 < lam) : ∃ C δ : ℝ, 0 < δ ∧ PieceBound lam p C δ := by
  have hp0 : 0 < p := by linarith
  have hS0 : 0 ≤ 1 / p - 1 / 2 := by
    rw [sub_nonneg]; gcongr; linarith
  have hS1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp1
  refine pieceBound_of_local hl hp1.le hS0 (by linarith) (by linarith)
    fun R a b h z r hr g hg hgb hgs ↦ ?_
  have hK := h.integrable_pieceKernel hl
  have hq : 4 ≤ p.conjExponent := by
    rw [Real.conjExponent, le_div_iff₀ (by linarith)]
    linarith
  have h1 := eLpNorm_two_conv_le hK (pieceKernel_neg lam a b)
    (Real.HolderConjugate.conjExponent hp1)
    (fun g hg hg2 ↦ h.eLpNorm_conv_pieceKernel_le hl hg hg2 hq)
    (memLp_one_iff_integrable.1 (memLp_of_ball_support hg hgb hgs 1))
    (memLp_of_ball_support hg hgb hgs 2) hgb
  have h2 := eLpNorm_le_of_ball_support
    (g := (Metric.ball z r).indicator (conv g (pieceKernel lam a b)))
    ((aestronglyMeasurable_conv hg.aestronglyMeasurable hK.1).indicator measurableSet_ball)
    (z := z) (r := 2 * r) (fun x hx ↦ indicator_of_notMem (fun hx' ↦ hx
      (Metric.ball_subset_ball (by linarith) hx')) _) (p := ENNReal.ofReal p) (q := 2)
    (by rw [ENNReal.ofReal_le_iff_le_toReal (by norm_num)]; norm_num; linarith)
  rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat] at h2
  refine h2.trans ?_
  rw [mul_right_comm]
  gcongr
  exact (eLpNorm_indicator_le _ measurableSet_ball.nullMeasurableSet).trans h1

-- For `λ > 1` there are `C` and `δ > 0` such that the integral of `‖pieceKernel λ a b‖` over `ℝ³`
-- is at most `C R^(-δ)` for all `R`, `a` and `b` with `IsPiece R a b`.
private lemma exists_lintegral_pieceKernel_le {lam : ℝ} (hl : 1 < lam) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ R a b : ℝ, IsPiece R a b →
      ∫⁻ x, ‖pieceKernel lam a b x‖ₑ ≤ ENNReal.ofReal (C * R ^ (-δ)) := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨C, δ, ε, hC, hδ, hε, hb⟩ :=
    exists_scale_bound hl0 (S := 1 / 2) (by norm_num) le_rfl (by linarith)
  refine ⟨2 * C, δ, hδ, fun R a b h ↦ ?_⟩
  have hR0 := h.pos
  obtain ⟨hb1, hb2⟩ := hb R h.one_le
  set ρ := R ^ (1 + ε) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hm := h.integrable_pieceSymbol hl0
  have hK := h.integrable_pieceKernel hl0
  have hm2 : ∫⁻ ξ, ‖pieceSymbol lam a b ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (l2Bound lam R) ^ 2 := by
    refine (h.lintegral_pieceSymbol_sq_le hl0).trans ?_
    have := weightBound_pos hl0 hR0
    rw [l2Bound]
    gcongr
    have : 0 < 12 * Real.exp 1 + Real.exp 1 * (4 * (lam + 2)) := by positivity
    linarith
  have hmL2 : MemLp (pieceSymbol lam a b) 2 := by
    have h1 : eLpNorm (pieceSymbol lam a b) 2 volume ^ 2 < ∞ := by
      rw [sq_eLpNorm_two hm.1]
      exact hm2.trans_lt (by finiteness)
    change eLpNorm (pieceSymbol lam a b) 2 volume < ∞
    simpa using h1
  have hK2 : ∫⁻ x, ‖pieceKernel lam a b x‖ₑ ^ 2 ≤ ENNReal.ofReal (l2Bound lam R) ^ 2 := by
    rw [← sq_eLpNorm_two hK.1, pieceKernel, eLpNorm_fourierInv hm, eLpNorm_fourier hm hmL2,
      sq_eLpNorm_two hm.1]
    exact hm2
  have hnear : ∫⁻ x in Metric.ball (0 : R3) ρ, ‖pieceKernel lam a b x‖ₑ ≤
      ENNReal.ofReal (C * R ^ (-δ)) := by
    refine le_trans ?_ hb1
    apply le_of_sq_le
    calc (∫⁻ x in Metric.ball (0 : R3) ρ, ‖pieceKernel lam a b x‖ₑ) ^ 2
        ≤ (∫⁻ x in Metric.ball (0 : R3) ρ, ‖pieceKernel lam a b x‖ₑ ^ 2) *
            ∫⁻ x in Metric.ball (0 : R3) ρ, 1 :=
          sq_lintegral_le (hK.1.restrict.eNorm.pow_const 2) aemeasurable_const fun x ↦ by
            rw [mul_one]
      _ ≤ ENNReal.ofReal (l2Bound lam R) ^ 2 * volume (Metric.ball (0 : R3) (2 * ρ)) := by
          gcongr
          · exact (setLIntegral_le_lintegral _ _).trans hK2
          · rw [setLIntegral_one]
            exact measure_mono (Metric.ball_subset_ball (by linarith))
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast (volume _ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
          norm_num
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : R3)) (ε := ρ))]
  refine (add_le_add hnear ((h.lintegral_pieceKernel_tail hl0 hρ0).trans hb2)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

-- Let `λ > 0`, and let `1 ≤ p ≤ 4/3` or `4 ≤ p < ∞`. If `3 |1/p - 1/2| - 1/2 < λ`, then
-- `PieceBound λ p C δ` holds for some `C` and some `δ > 0`.
private lemma exists_pieceBound {lam p : ℝ} (hl : 0 < lam) (hp : 1 ≤ p) (hr : 4 ≤ p ∨ p ≤ 4 / 3)
    (hc : 3 * |1 / p - 1 / 2| - 1 / 2 < lam) : ∃ C δ : ℝ, 0 < δ ∧ PieceBound lam p C δ := by
  have hp0 : 0 < p := by linarith
  rcases hr with hr | hr
  · have h1 : 1 / p ≤ 1 / 2 := by gcongr; linarith
    rw [abs_of_nonpos (by linarith)] at hc
    exact exists_pieceBound_high hl hr (by linarith)
  · have h1 : 1 / 2 ≤ 1 / p := by gcongr; linarith
    rw [abs_of_nonneg (by linarith)] at hc
    rcases hp.eq_or_lt with rfl | hp1
    · obtain ⟨C, δ, hδ, h⟩ := exists_lintegral_pieceKernel_le (lam := lam)
        (by norm_num at hc; linarith)
      refine ⟨C, δ, hδ, fun R a b hP f hf _ ↦ ?_⟩
      refine (eLpNorm_conv_le hf.aestronglyMeasurable (hP.integrable_pieceKernel hl).1
        le_rfl).trans ?_
      rw [mul_comm]
      gcongr
      exact h R a b hP
    · exact exists_pieceBound_low hl hp1 hr (by linarith)

/-! ### Summation over the dyadic pieces -/

private lemma isPiece_pos (n : ℕ) : IsPiece (2 ^ n) (2 ^ n - 1) (2 ^ (n + 1) - 1) := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨h1, ?_, ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [pow_succ]; linarith
  · rw [pow_succ]; linarith
  · rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1]
  · rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2, pow_succ (2 : ℝ) n]

private lemma isPiece_neg (n : ℕ) : IsPiece (2 ^ n) (-(2 ^ (n + 1) - 1)) (-(2 ^ n - 1)) := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨h1, ?_, ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [pow_succ]; linarith
  · rw [pow_succ]; linarith
  · rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.2]
  · rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.1, pow_succ (2 : ℝ) n]

private lemma monotone_two_pow_sub : Monotone fun n : ℕ ↦ (2 : ℝ) ^ n - 1 := by
  intro m n h
  have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
  simpa using this

private lemma iUnion_Ioc_pos : ⋃ n : ℕ, Ioc ((2 : ℝ) ^ n - 1) (2 ^ (n + 1) - 1) = Ioi 0 := by
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := iUnion_Ioc_map_succ_eq_Ioi (fun n ↦ monotone_two_pow_sub bot_le)
    (not_bddAbove_of_tendsto_atTop ht)
  simpa using h

private lemma iUnion_Ioc_neg :
    ⋃ n : ℕ, Ioc (-((2 : ℝ) ^ (n + 1) - 1)) (-(2 ^ n - 1)) = Iic 0 := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Iic]
  constructor
  · rintro ⟨n, -, h⟩
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  · intro h
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := 1 - x) (y := (2 : ℝ)) (by linarith)
      (by norm_num)
    exact ⟨n, by linarith, by linarith⟩

/-- The sum of the symbols of the two pieces at scale `2^n`, `[2^n - 1, 2^(n+1) - 1]` and
`[-(2^(n+1) - 1), -(2^n - 1)]`. -/
private noncomputable def dyadicSymbol (lam : ℝ) (n : ℕ) : R3 → ℂ :=
  pieceSymbol lam (2 ^ n - 1) (2 ^ (n + 1) - 1) +
    pieceSymbol lam (-(2 ^ (n + 1) - 1)) (-(2 ^ n - 1))

/-- The sum of the kernels of the two pieces in `dyadicSymbol λ n`. -/
private noncomputable def dyadicKernel (lam : ℝ) (n : ℕ) : R3 → ℂ :=
  pieceKernel lam (2 ^ n - 1) (2 ^ (n + 1) - 1) +
    pieceKernel lam (-(2 ^ (n + 1) - 1)) (-(2 ^ n - 1))

/-- The symbol: the real power `radialCutoff ξ ^ λ` of `(1 - ‖ξ‖ ^ 2)₊`, as a complex number. -/
private noncomputable def brSymbol (lam : ℝ) (ξ : R3) : ℂ := ((radialCutoff ξ ^ lam : ℝ) : ℂ)

private lemma pieceSymbol_eq_setIntegral (lam a b : ℝ) (ξ : R3) :
    pieceSymbol lam a b ξ = ∫ τ in Ioc a b,
      laplaceWeight lam τ * cexp (tauL 1 (2 * Real.pi * τ) * (1 - ‖ξ‖ ^ 2 : ℝ)) := by
  rw [pieceSymbol_eq_integral, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Ioc a b
  · simp [truncWeight, indicator_of_mem hτ]
  · simp [truncWeight, indicator_of_notMem hτ]

private lemma hasSum_dyadicSymbol {lam : ℝ} (hl : 0 < lam) (ξ : R3) :
    HasSum (fun n ↦ dyadicSymbol lam n ξ) (brSymbol lam ξ) := by
  let F : ℝ → ℂ := fun τ ↦
    laplaceWeight lam τ * cexp (tauL 1 (2 * Real.pi * τ) * (1 - ‖ξ‖ ^ 2 : ℝ))
  have hi : Integrable F := by
    refine (integrable_laplaceWeight hl).mul_bdd (c := Real.exp (1 - ‖ξ‖ ^ 2)) ?_
      (Eventually.of_forall fun τ ↦ ?_)
    · have := continuous_tauL 1
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Complex.norm_exp, Complex.re_mul_ofReal, tauL_re, one_mul]
  have h1 := hasSum_integral_iUnion (μ := (volume : Measure ℝ)) (f := F)
    (s := fun n : ℕ ↦ Ioc ((2 : ℝ) ^ n - 1) (2 ^ (n + 1) - 1)) (fun n ↦ measurableSet_Ioc)
    monotone_two_pow_sub.pairwise_disjoint_on_Ioc_succ hi.integrableOn
  have h2 := hasSum_integral_iUnion (μ := (volume : Measure ℝ)) (f := F)
    (s := fun n : ℕ ↦ Ioc (-((2 : ℝ) ^ (n + 1) - 1)) (-(2 ^ n - 1))) (fun n ↦ measurableSet_Ioc)
    monotone_two_pow_sub.neg.pairwise_disjoint_on_Ioc_succ hi.integrableOn
  rw [iUnion_Ioc_pos] at h1
  rw [iUnion_Ioc_neg] at h2
  have h3 := h1.add h2
  rw [add_comm (∫ τ in Ioi 0, _),
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn,
    integral_laplaceWeight hl] at h3
  simpa only [dyadicSymbol, Pi.add_apply, pieceSymbol_eq_setIntegral, brSymbol, radialCutoff]
    using h3

private lemma norm_dyadicSymbol_le {lam : ℝ} (hl : 0 < lam) (n : ℕ) (ξ : R3) :
    ‖dyadicSymbol lam n ξ‖ ≤ (2 * (Real.Gamma (lam + 1) * 2 ^ (lam + 1))) *
      ((2 : ℝ) ^ (-lam)) ^ n * Real.exp (1 - ‖ξ‖ ^ 2) := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have h0 : weightBound lam (2 ^ n) * 2 ^ n =
      Real.Gamma (lam + 1) * 2 ^ (lam + 1) * ((2 : ℝ) ^ (-lam)) ^ n := by
    rw [weightBound_eq lam hR, mul_assoc]
    congr 1
    rw [← Real.rpow_add_one hR.ne', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have h1 : ∀ a b : ℝ, IsPiece (2 ^ n) a b → ‖pieceSymbol lam a b ξ‖ ≤
      Real.Gamma (lam + 1) * 2 ^ (lam + 1) * ((2 : ℝ) ^ (-lam)) ^ n * Real.exp (1 - ‖ξ‖ ^ 2) := by
    intro a b h
    rw [norm_pieceSymbol, mul_comm]
    gcongr
    exact (h.norm_lineSymbol_le hl _).trans h0.le
  calc ‖dyadicSymbol lam n ξ‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ := add_le_add (h1 _ _ (isPiece_pos n)) (h1 _ _ (isPiece_neg n))
    _ = _ := by ring

private lemma integrable_dyadicSymbol {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    Integrable (dyadicSymbol lam n) :=
  ((isPiece_pos n).integrable_pieceSymbol hl).add ((isPiece_neg n).integrable_pieceSymbol hl)

private lemma fourierInv_dyadicSymbol {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    𝓕⁻ (dyadicSymbol lam n) = dyadicKernel lam n :=
  fourierInv_add' ((isPiece_pos n).integrable_pieceSymbol hl)
    ((isPiece_neg n).integrable_pieceSymbol hl)

private lemma integrable_dyadicKernel {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    Integrable (dyadicKernel lam n) :=
  ((isPiece_pos n).integrable_pieceKernel hl).add ((isPiece_neg n).integrable_pieceKernel hl)

-- Let `λ > 0` and let `w : ℝ³ → ℂ` be continuous and bounded. Then for every `x` the series
-- `∑ₙ 𝓕⁻ (dyadicSymbol λ n * w) x` converges unconditionally to `𝓕⁻ (brSymbol λ * w) x`.
private lemma hasSum_fourierInv_dyadicSymbol {lam : ℝ} (hl : 0 < lam) {w : R3 → ℂ}
    (hw : Continuous w) {B : ℝ} (hB : ∀ ξ, ‖w ξ‖ ≤ B) (x : R3) :
    HasSum (fun n ↦ 𝓕⁻ (fun ξ ↦ dyadicSymbol lam n ξ * w ξ) x)
      (𝓕⁻ (fun ξ ↦ brSymbol lam ξ * w ξ) x) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hi : ∀ n, Integrable fun ξ ↦
      cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) • (dyadicSymbol lam n ξ * w ξ) := by
    intro n
    have h1 : Integrable fun ξ ↦ dyadicSymbol lam n ξ * w ξ :=
      (integrable_dyadicSymbol hl n).mul_bdd hw.aestronglyMeasurable (Eventually.of_forall hB)
    refine h1.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  set c := 2 * (Real.Gamma (lam + 1) * 2 ^ (lam + 1)) with hc
  have hG : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hc0 : 0 < c := by positivity
  have hr : (2 : ℝ) ^ (-lam) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable fun n : ℕ ↦
      ∫ ξ, ‖cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) • (dyadicSymbol lam n ξ * w ξ)‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun ξ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left
        (c * B * ∫ ξ : R3, Real.exp (1 - ‖ξ‖ ^ 2)))
    calc _ ≤ ∫ ξ : R3, (c * B * ((2 : ℝ) ^ (-lam)) ^ n) * Real.exp (1 - ‖ξ‖ ^ 2) := by
          refine integral_mono (hi n).norm (integrable_exp_one_sub.const_mul _) fun ξ ↦ ?_
          simp only [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          calc ‖dyadicSymbol lam n ξ‖ * ‖w ξ‖
              ≤ (c * ((2 : ℝ) ^ (-lam)) ^ n * Real.exp (1 - ‖ξ‖ ^ 2)) * B := by
                gcongr
                · exact norm_dyadicSymbol_le hl n ξ
                · exact hB ξ
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have h2 : ∀ ξ, ∑' n, cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) • (dyadicSymbol lam n ξ * w ξ) =
      cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) • (brSymbol lam ξ * w ξ) := fun ξ ↦
    (((hasSum_dyadicSymbol hl ξ).mul_right (w ξ)).const_smul _).tsum_eq
  simp_rw [h2] at h
  simpa only [Real.fourierInv_eq'] using h

-- Let `G n` and `F` be a.e. strongly measurable functions from `ℝ³` to `ℂ` such that for every `x`
-- the series `∑ₙ G n x` converges unconditionally to `F x`. Then `‖F‖_p ≤ ∑ₙ ‖G n‖_p` for
-- `1 ≤ p ≤ ∞`.
private lemma eLpNorm_le_tsum_of_hasSum {G : ℕ → R3 → ℂ} {F : R3 → ℂ}
    (hG : ∀ n, AEStronglyMeasurable (G n)) (hF : AEStronglyMeasurable F)
    (h : ∀ x, HasSum (fun n ↦ G n x) (F x)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm F p volume ≤ ∑' n, eLpNorm (G n) p volume := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun N : ℕ ↦ ∑ n ∈ Finset.range N, G n)
    (Eventually.of_forall fun N ↦ (eLpNorm_sum_le hp).trans (sum_le_tsum _))
    (fun N ↦ Finset.aestronglyMeasurable_sum _ fun n _ ↦ hG n) hF
    (Eventually.of_forall fun x ↦ ?_)
  simpa only [Finset.sum_apply] using (h x).tendsto_sum_nat

private lemma tsum_scale_ne_top (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-δ)) ≠ ∞ := by
  have hr : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : ∀ n : ℕ, C * ((2 : ℝ) ^ n) ^ (-δ) = C * ((2 : ℝ) ^ (-δ)) ^ n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ)]
  simp_rw [h1]
  exact ((summable_geometric_of_lt_one (by positivity) hr).mul_left C).tsum_ofReal_ne_top

/-! ### The Bochner--Riesz operator -/

private lemma continuous_brSymbol {lam : ℝ} (hl : 0 < lam) : Continuous (brSymbol lam) := by
  have h1 : Continuous radialCutoff := by unfold radialCutoff; fun_prop
  exact Complex.continuous_ofReal.comp (h1.rpow_const fun _ ↦ Or.inr hl.le)

private lemma integrable_brSymbol {lam : ℝ} (hl : 0 < lam) : Integrable (brSymbol lam) := by
  refine integrable_exp_one_sub.mono' (continuous_brSymbol hl).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  have h0 : 0 ≤ radialCutoff ξ := le_max_right _ _
  rw [brSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖ξ‖ ^ 2 ≤ 1
  · refine (Real.rpow_le_one h0 (max_le (by linarith [sq_nonneg ‖ξ‖]) zero_le_one) hl.le).trans ?_
    exact Real.one_le_exp (by linarith)
  · have : radialCutoff ξ = 0 := max_eq_right (by linarith)
    rw [this, Real.zero_rpow hl.ne']
    exact Real.exp_nonneg _

/-- The operator `f ↦ 𝓕⁻ (brSymbol λ * 𝓕 f)`. -/
private noncomputable def brOp (lam : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
  𝓕⁻ (fun ξ ↦ brSymbol lam ξ * 𝓕 f ξ)

private lemma bochnerRiesz_eq (order : ℝ) (f : Schwartz3) :
    bochnerRiesz order f = brOp order f := rfl

private lemma integrable_brSymbol_mul {lam : ℝ} (hl : 0 < lam) {f : R3 → ℂ} (hf : Integrable f) :
    Integrable fun ξ ↦ brSymbol lam ξ * 𝓕 f ξ :=
  (integrable_brSymbol hl).mul_bdd (c := ∫ v, ‖f v‖) (continuous_fourier hf).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ Real.norm_fourier_le_integral_norm _ _)

-- Let `λ > 0`, `1 ≤ p < ∞` and `δ > 0`, and suppose that `PieceBound λ p C δ` holds. Then there is
-- a finite `D ≥ 0` with `‖brOp λ f‖_p ≤ D * ‖f‖_p` for all bounded measurable integrable `f`.
private lemma exists_eLpNorm_brOp_le {lam : ℝ} (hl : 0 < lam) {p : ℝ} (hp : 1 ≤ p) {C δ : ℝ}
    (hδ : 0 < δ) (h : PieceBound lam p C δ) :
    ∃ D : ℝ≥0, ∀ f : R3 → ℂ, Measurable f → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) → Integrable f →
      eLpNorm (brOp lam f) (ENNReal.ofReal p) volume ≤
        D * eLpNorm f (ENNReal.ofReal p) volume := by
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  set S := ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-δ)) with hS
  have hST : S ≠ ∞ := tsum_scale_ne_top C hδ
  refine ⟨(2 * S).toNNReal, fun f hf hfb hfi ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  have hsum : ∀ x, HasSum (fun n ↦ conv f (dyadicKernel lam n) x) (brOp lam f x) := by
    intro x
    refine (hasSum_fourierInv_dyadicSymbol hl (continuous_fourier hfi)
      (Real.norm_fourier_le_integral_norm f) x).congr_fun fun n ↦ ?_
    rw [← fourierInv_dyadicSymbol hl, conv_fourierInv (integrable_dyadicSymbol hl n) hfi]
  refine (eLpNorm_le_tsum_of_hasSum (fun n ↦ aestronglyMeasurable_conv hf.aestronglyMeasurable
    (integrable_dyadicKernel hl n).1) (continuous_fourierInv
      (integrable_brSymbol_mul hl hfi)).aestronglyMeasurable hsum hP1).trans ?_
  obtain ⟨M, hM⟩ := hfb
  calc ∑' n, eLpNorm (conv f (dyadicKernel lam n)) (ENNReal.ofReal p) volume
      ≤ ∑' n : ℕ, 2 * ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-δ)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [dyadicKernel, conv_add hf.aestronglyMeasurable hM
          ((isPiece_pos n).integrable_pieceKernel hl) ((isPiece_neg n).integrable_pieceKernel hl)]
        refine (eLpNorm_add_le hP1).trans ((add_le_add (h _ _ _ (isPiece_pos n) f hf ⟨M, hM⟩)
          (h _ _ _ (isPiece_neg n) f hf ⟨M, hM⟩)).trans (le_of_eq ?_))
        ring
    _ = 2 * S * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

-- For `λ > 1`, `𝓕⁻ (brSymbol λ)` is integrable.
private lemma integrable_fourierInv_brSymbol {lam : ℝ} (hl : 1 < lam) :
    Integrable (𝓕⁻ (brSymbol lam)) := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨C, δ, hδ, h⟩ := exists_lintegral_pieceKernel_le hl
  have hs : ∀ x, HasSum (fun n ↦ dyadicKernel lam n x) (𝓕⁻ (brSymbol lam) x) := by
    intro x
    have h2 := hasSum_fourierInv_dyadicSymbol hl0 (w := fun _ ↦ 1) continuous_const (B := 1)
      (by simp) x
    simp only [mul_one] at h2
    refine h2.congr_fun fun n ↦ ?_
    rw [← fourierInv_dyadicSymbol hl0]
  have h3 := eLpNorm_le_tsum_of_hasSum (fun n ↦ (integrable_dyadicKernel hl0 n).1)
    (continuous_fourierInv (integrable_brSymbol hl0)).aestronglyMeasurable hs le_rfl
  rw [← memLp_one_iff_integrable]
  have h4 : ∀ n, eLpNorm (dyadicKernel lam n) 1 volume ≤
      2 * ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-δ)) := by
    intro n
    rw [dyadicKernel]
    refine (eLpNorm_add_le le_rfl).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm ((isPiece_pos n).integrable_pieceKernel hl0).1,
      eLpNorm_one_eq_lintegral_eNorm ((isPiece_neg n).integrable_pieceKernel hl0).1, two_mul]
    exact add_le_add (h _ _ _ (isPiece_pos n)) (h _ _ _ (isPiece_neg n))
  refine h3.trans_lt ((tsum_le_tsum h4).trans_lt ?_)
  rw [ENNReal.tsum_mul_left]
  have := tsum_scale_ne_top C hδ
  finiteness

/-! ### Bounded extensions -/

private lemma brOp_add {order : ℝ} (ho : 0 < order) (f g : Schwartz3) :
    brOp order (f + g : Schwartz3) = brOp order f + brOp order g := by
  have h1 : 𝓕 ((f + g : Schwartz3) : R3 → ℂ) = 𝓕 (f : R3 → ℂ) + 𝓕 (g : R3 → ℂ) :=
    fourier_add' f.integrable g.integrable
  have h2 : (fun ξ ↦ brSymbol order ξ * 𝓕 ((f + g : Schwartz3) : R3 → ℂ) ξ) =
      (fun ξ ↦ brSymbol order ξ * 𝓕 (f : R3 → ℂ) ξ) +
        fun ξ ↦ brSymbol order ξ * 𝓕 (g : R3 → ℂ) ξ := by
    ext ξ
    simp only [h1, Pi.add_apply, mul_add]
  rw [brOp, h2, fourierInv_add' (integrable_brSymbol_mul ho f.integrable)
    (integrable_brSymbol_mul ho g.integrable)]
  rfl

private lemma brOp_smul (order : ℝ) (c : ℂ) (f : Schwartz3) :
    brOp order (c • f : Schwartz3) = c • brOp order f := by
  ext x
  simp only [brOp, Pi.smul_apply, Real.fourierInv_eq', ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have h2 : 𝓕 ((c • f : Schwartz3) : R3 → ℂ) ξ = c * 𝓕 (f : R3 → ℂ) ξ := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  simp only [h2, smul_eq_mul]
  ring

-- Let `1 ≤ p < ∞`, `order > 0` and `0 ≤ D < ∞`. If `‖brOp order f‖_p ≤ D * ‖f‖_p` for every
-- Schwartz function `f`, then `HasBoundedExtension p hp order` holds.
private lemma hasBoundedExtension_of_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {order : ℝ}
    (ho : 0 < order) {D : ℝ≥0}
    (h : ∀ f : Schwartz3, eLpNorm (brOp order f) p volume ≤ D * eLpNorm (f : R3 → ℂ) p volume) :
    HasBoundedExtension p hp order := by
  have hF : Fact (1 ≤ p) := ⟨hp⟩
  have hmem : ∀ f : Schwartz3, MemLp (brOp order f) p (volume : Measure R3) := fun f ↦
    (h f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (f.eLpNorm_lt_top p))
  let S : Schwartz3 →ₗ[ℂ] Lp ℂ p (volume : Measure R3) :=
    { toFun := fun f ↦ (hmem f).toLp (brOp order f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [brOp_add ho])
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [brOp_smul]) }
  let e : Schwartz3 →ₗ[ℂ] Lp ℂ p (volume : Measure R3) :=
    (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure R3)).toLinearMap
  have he : DenseRange e :=
    SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure R3)) hpt
  have hb : ∃ C : ℝ, ∀ f, ‖S f‖ ≤ C * ‖e f‖ := by
    refine ⟨D, fun f ↦ ?_⟩
    change ‖(hmem f).toLp (brOp order f)‖ ≤ D * ‖f.toLp p (volume : Measure R3)‖
    rw [Lp.norm_toLp, SchwartzMap.norm_toLp, ← ENNReal.coe_toReal D, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.eLpNorm_lt_top p).ne) (h f)
  exact ⟨ho, S.extendOfNorm e, fun f ↦ ⟨integrable_brSymbol_mul ho f.integrable, hmem f,
    LinearMap.extendOfNorm_eq he hb f⟩⟩

-- For `order > 1`, `HasBoundedExtension ∞ le_top order` holds.
private lemma hasBoundedExtension_top {order : ℝ} (ho : 1 < order) :
    HasBoundedExtension ∞ le_top order := by
  have ho0 : 0 < order := by linarith
  have hK := integrable_fourierInv_brSymbol ho
  set K := 𝓕⁻ (brSymbol order) with hKd
  have hae : ∀ g : Lp ℂ ∞ (volume : Measure R3), ∀ᵐ y, ‖g y‖ ≤ ‖g‖ := by
    intro g
    filter_upwards [ae_le_eLpNormEssSup (f := (g : R3 → ℂ)) (μ := (volume : Measure R3))] with y hy
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), ← Lp.eNorm_def, ← ofReal_norm,
      ← ofReal_norm] at hy
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 hy
  have hi : ∀ (g : Lp ℂ ∞ (volume : Measure R3)) (x : R3), Integrable fun y ↦ g y * K (x - y) :=
    fun g x ↦ (hK.comp_sub_left x).bdd_mul (c := ‖g‖) (Lp.aestronglyMeasurable g) (hae g)
  have hb : ∀ (g : Lp ℂ ∞ (volume : Measure R3)) (x : R3),
      ‖conv g K x‖ ≤ (∫ y, ‖K y‖) * ‖g‖ := by
    intro g x
    rw [conv_apply, mul_comm, ← integral_const_mul,
      ← integral_sub_left_eq_self (fun y ↦ ‖g‖ * ‖K y‖) volume x]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (hi g x).norm ((hK.norm.const_mul _).comp_sub_left x) ?_
    filter_upwards [hae g] with y hy
    rw [norm_mul]
    gcongr
  have hm : ∀ g : Lp ℂ ∞ (volume : Measure R3), AEStronglyMeasurable (conv g K) := fun g ↦
    aestronglyMeasurable_conv (Lp.aestronglyMeasurable g) hK.1
  have hmem : ∀ g : Lp ℂ ∞ (volume : Measure R3), MemLp (conv g K) ∞ := fun g ↦
    memLp_top_of_bound (hm g) _ (Eventually.of_forall (hb g))
  let S : Lp ℂ ∞ (volume : Measure R3) →ₗ[ℂ] Lp ℂ ∞ (volume : Measure R3) :=
    { toFun := fun g ↦ (hmem g).toLp (conv g K)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
        rw [Pi.add_apply, conv_apply, conv_apply, conv_apply, ← integral_add (hi f x) (hi g x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, add_mul]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, conv_apply, conv_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] }
  have hSb : ∀ g, ‖S g‖ ≤ (∫ y, ‖K y‖) * ‖g‖ := by
    intro g
    change ‖(hmem g).toLp (conv g K)‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hm g)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hb g)))
  have hcv : ∀ f : Schwartz3,
      conv (f.toLp ∞ (volume : Measure R3)) K = bochnerRiesz order f := by
    intro f
    rw [bochnerRiesz_eq, brOp, ← conv_fourierInv (integrable_brSymbol ho0) f.integrable, ← hKd]
    ext x
    rw [conv_apply, conv_apply]
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp ∞ (volume : Measure R3)] with y hy
    rw [hy]
  refine ⟨ho0, S.mkContinuous _ hSb, fun f ↦
    ⟨integrable_brSymbol_mul ho0 f.integrable, ?_, ?_⟩⟩
  · rw [← hcv]
    exact hmem _
  · exact MemLp.toLp_congr (hmem _) _ (Eventually.of_forall fun x ↦ by rw [hcv])

/-- The threshold `4` is admissible. -/
private lemma admissibleGamma_four : AdmissibleGamma 4 := by
  refine ⟨by norm_num, fun p p' hp hpp' hmax order horder ↦ ?_⟩
  have ho0 : 0 < order := (le_max_left _ _).trans_lt horder
  have hcrit : 3 * |(p⁻¹).toReal - 1 / 2| - 1 / 2 < order := (le_max_right _ _).trans_lt horder
  rcases eq_or_ne p ∞ with rfl | hpt
  · refine hasBoundedExtension_top ?_
    norm_num [abs_of_neg] at hcrit
    linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q := p.toReal with hq
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hpt
  have hq1 : 1 ≤ q := by
    rw [hq, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp
  have hr : 4 ≤ q ∨ q ≤ 4 / 3 := by
    rcases le_max_iff.1 hmax with h4 | h4
    · left
      have : (4 : ℝ≥0∞).toReal ≤ q := ENNReal.toReal_mono hpt h4
      simpa using this
    · right
      have h1 : p⁻¹ + p'⁻¹ = 1 := ENNReal.holderConjugate_iff.1 hpp'
      have h2 : p'⁻¹ ≤ 4⁻¹ := ENNReal.inv_le_inv.2 h4
      have h3 : (p⁻¹).toReal + (p'⁻¹).toReal = 1 := by
        rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (h2.trans_lt (by norm_num)).ne, h1,
          ENNReal.toReal_one]
      have h5 : (p'⁻¹).toReal ≤ 1 / 4 := by
        have := ENNReal.toReal_mono (by norm_num) h2
        simpa using this
      rw [ENNReal.toReal_inv, ← hq] at h3
      have h6 : q ≤ (3 / 4)⁻¹ := by
        rw [← inv_inv q]
        exact inv_anti₀ (by norm_num) (by linarith)
      norm_num at h6 ⊢
      linarith
  rw [ENNReal.toReal_inv, ← hq, ← one_div] at hcrit
  obtain ⟨C, δ, hδ, hP⟩ := exists_pieceBound ho0 hq1 hr hcrit
  obtain ⟨D, hD⟩ := exists_eLpNorm_brOp_le ho0 hq1 hδ hP
  rw [hpq] at hD
  exact hasBoundedExtension_of_le hp hpt ho0 fun f ↦ hD f f.continuous.measurable
    ⟨_, fun x ↦ SchwartzMap.norm_le_seminorm ℝ f x⟩ f.integrable

/--
The upper bound `C77 ≤ 5` (`historicalUpperBoundFive`).

Optimization Problems record 77a lists `5` as the classical `TT*` range. Wu attributes to Tomas
the Bochner--Riesz conjecture in `ℝⁿ` for $\max\{p, p/(p-1)\} \ge 2(n+2)/(n-1)$, via a
`TT*` method.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of upper bounds; P. A. Tomas, A restriction
theorem for the Fourier transform, Bull. Amer. Math. Soc. 81 (1975), no. 2, 477–478,
https://doi.org/10.1090/S0002-9904-1975-13790-6; S. Wu, On the Bochner–Riesz operator in ℝ³,
J. Anal. Math. 149 (2023), no. 2, 677–718, https://doi.org/10.1007/s11854-022-0263-y
(arXiv:2008.13043v2, Introduction, p. 1).
-/
public theorem historicalUpperBoundFive_holds : historicalUpperBoundFive :=
  (sInf_le admissibleGamma_four).trans (by norm_num)

end MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
