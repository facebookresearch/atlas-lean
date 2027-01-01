/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.Pi
public import MathlibExt.Probability.KernelMeanEmbedding

/-!
# Characteristic translation-invariant kernels on `ℝ^d`

This module proves the characterization of characteristic translation-invariant kernels; its
main result is `isCharacteristic_iff_support_eq_univ`. A bounded continuous
translation-invariant kernel `k(x, y) = ψ(x - y)` on `ℝ^d` is the Fourier
transform of a finite nonnegative Borel measure `Λ` by Bochner's theorem,
`ψ(x) = ∫ exp(-i xᵀω) dΛ(ω)`. Sriperumbudur, Gretton, Fukumizu, Schölkopf and Lanckriet showed
that such a kernel is characteristic (its kernel mean embedding is injective on Borel probability
measures) exactly when `Λ` has full support. This covers the Gaussian, Laplacian and `B_{2n+1}`
spline kernels, whose spectra have full support, and excludes periodic kernels and the sinc
kernel, whose spectra do not. For sufficiency the proof writes the squared MMD as
`∫ |φ_P(ω) - φ_Q(ω)|² dΛ(ω)` in terms of the characteristic functions of `P` and `Q`
(Corollary 4(i)) and uses their uniqueness; for necessity it constructs `P ≠ Q` with equal
embeddings when `Λ` misses an open set (Lemma 16). Both steps are formalized below.

For a bounded continuous kernel every Borel probability measure has a Bochner integrable feature
map, so `KernelMeanEmbedding.IsCharacteristic` (injectivity on probability measures with
integrable feature map) is the paper's notion here. The dimension is `d ≥ 1`: on the one-point
space `ℝ^0` every kernel is characteristic, while the zero measure has empty support.

Reference: B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf and G. R. G. Lanckriet,
"Hilbert space embeddings and metrics on probability measures", *J. Mach. Learn. Res.* **11**
(2010), 1517–1561, Theorem 9 (with Assumption 1 and equation (11)).
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.KernelMeanEmbedding
open scoped InnerProductSpace FourierTransform

namespace MathlibExt.Probability.TranslationInvariantCharacteristicKernelWanted

section Helpers

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]

private lemma kernelValue_eq_charFun (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
    ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ) (x y : EuclideanSpace ℝ (Fin d)) :
    (kernelValue H x y : ℂ) = MeasureTheory.charFun Λ (-(x - y)) := by
  rw [hk x y]
  simp only [MeasureTheory.charFun_apply]
  congr 1
  ext ω
  rw [inner_neg_right, real_inner_comm ω (x - y)]
  simp

private lemma kernelValue_diag (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
    ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelValue H x x = Λ.real Set.univ := by
  simpa using kernelValue_eq_charFun Λ hk x x

private lemma continuous_kernelValue (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
    ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      kernelValue H p.1 p.2 := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      kernelValue H p.1 p.2) =
      fun p => (MeasureTheory.charFun Λ (-(p.1 - p.2))).re := by
    funext p
    have h := kernelValue_eq_charFun Λ hk p.1 p.2
    have := congrArg Complex.re h
    simpa using this
  rw [heq]
  exact Complex.continuous_re.comp (MeasureTheory.continuous_charFun.comp
    ((continuous_fst.sub continuous_snd).neg))

private lemma integrable_featureMap (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
    ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] : Integrable (featureMap H) μ := by
  apply integrable_featureMap_of_integrable_sqrt
  · exact (continuous_featureMap_of_continuous_kernelValue
      (continuous_kernelValue Λ hk)).aestronglyMeasurable
  · have hdiag : (fun x => √(kernelValue H x x)) = fun _ => √(Λ.real Set.univ) := by
      funext x
      rw [kernelValue_diag Λ hk]
    rw [hdiag]
    exact integrable_const _

private lemma double_integral
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
      ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((∫ z, kernelValue H z.1 z.2 ∂(μ.prod ν) : ℝ) : ℂ) =
      ∫ ω, MeasureTheory.charFun μ (-ω) * (starRingEnd ℂ) (MeasureTheory.charFun ν (-ω)) ∂Λ := by
  have hprod : ∀ ω : EuclideanSpace ℝ (Fin d),
      MeasureTheory.charFun μ (-ω) * (starRingEnd ℂ) (MeasureTheory.charFun ν (-ω)) =
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          Complex.exp (-((⟪z.1, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪z.2, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂(μ.prod ν) := by
    intro ω
    have hconj : (starRingEnd ℂ) (MeasureTheory.charFun ν (-ω)) =
        MeasureTheory.charFun ν ω := by
      rw [MeasureTheory.charFun_neg]
      simp
    rw [hconj, MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
      ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with z
    congr 1
    rw [inner_neg_right]
    simp
  have hexp : ∀ ω : EuclideanSpace ℝ (Fin d),
      ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Complex.exp (-((⟪z.1, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((⟪z.2, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((⟪z.1 - z.2, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    intro ω z
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    push_cast
    ring
  have hcont : Continuous (Function.uncurry fun (ω : EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      Complex.exp (-((⟪z.1, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((⟪z.2, ω⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hint : Integrable (Function.uncurry fun (ω : EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      Complex.exp (-((⟪z.1, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((⟪z.2, ω⟫_ℝ : ℝ) : ℂ) * Complex.I)) (Λ.prod (μ.prod ν)) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) => (1 : ℂ))
        (Λ.prod (μ.prod ν)) :=
      integrable_const _
    refine h1.mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨ω, z⟩ := p
    have e1 : ‖Complex.exp (-(↑⟪z.1, ω⟫_ℝ * Complex.I))‖ = 1 := by
      rw [show -(↑⟪z.1, ω⟫_ℝ * Complex.I) =
        ((-⟪z.1, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [Function.uncurry_apply_pair, norm_mul, neg_mul, e1,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_one, le_refl]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => hprod ω),
    integral_integral_swap hint]
  have hcast : ((∫ z, kernelValue H z.1 z.2 ∂(μ.prod ν) : ℝ) : ℂ) =
      ∫ z, ((kernelValue H z.1 z.2 : ℝ) : ℂ) ∂(μ.prod ν) := integral_ofReal.symm
  rw [hcast]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => hexp ω z)]
  exact hk z.1 z.2

private lemma norm_meanEmbedding_sub_sq
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
      ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ‖meanEmbedding H μ - meanEmbedding H ν‖ ^ 2 =
      ∫ ω, ‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖ ^ 2 ∂Λ := by
  have hinner (ρ σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
      [IsFiniteMeasure σ] :
      (⟪meanEmbedding H ρ, meanEmbedding H σ⟫_ℝ : ℂ) =
        ∫ ω, MeasureTheory.charFun ρ (-ω) * (starRingEnd ℂ) (MeasureTheory.charFun σ (-ω)) ∂Λ := by
    rw [inner_meanEmbedding_eq_integral_prod (integrable_featureMap Λ hk ρ)
      (integrable_featureMap Λ hk σ)]
    exact double_integral Λ hk ρ σ
  have hinte : ∀ (ρ σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
      [IsFiniteMeasure σ],
      Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
        MeasureTheory.charFun ρ (-ω) * (starRingEnd ℂ) (MeasureTheory.charFun σ (-ω))) Λ := by
    intro ρ σ _ _
    have hbound : Integrable (fun _ : EuclideanSpace ℝ (Fin d) =>
        ρ.real Set.univ * σ.real Set.univ) Λ := integrable_const _
    refine hbound.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (MeasureTheory.norm_charFun_le _) (MeasureTheory.norm_charFun_le _)
      (norm_nonneg _) measureReal_nonneg
  -- Expand both differences before integrating, keeping the two cross terms separate.
  apply Complex.ofReal_injective
  rw [← real_inner_self_eq_norm_sq, inner_sub_left]
  simp only [inner_sub_right, Complex.ofReal_sub, hinner]
  rw [← integral_sub (hinte μ μ) (hinte μ ν), ← integral_sub (hinte ν μ) (hinte ν ν),
    ← integral_sub ((hinte μ μ).sub' (hinte μ ν)) ((hinte ν μ).sub' (hinte ν ν)),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, sub_mul, mul_sub, mul_sub]

private lemma charFun_eq_of_support_eq_univ
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
      ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ)
    (hsupp : Λ.support = Set.univ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : meanEmbedding H μ = meanEmbedding H ν) :
    MeasureTheory.charFun μ = MeasureTheory.charFun ν := by
  have hcontD : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω) := by
    exact (MeasureTheory.continuous_charFun.comp continuous_neg).sub
      (MeasureTheory.continuous_charFun.comp continuous_neg)
  have hcontf : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      ‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖ ^ 2 :=
    hcontD.norm.pow 2
  have hfi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      ‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖ ^ 2) Λ := by
    have hbound : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (4 : ℝ)) Λ :=
      integrable_const _
    refine hbound.mono' hcontf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hb : ∀ (τ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure τ] (ω),
        ‖MeasureTheory.charFun τ ω‖ ≤ 1 :=
      fun τ _ ω => MeasureTheory.norm_charFun_le_one ω
    have h1 : ‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖ ≤ 2 := by
      calc ‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖
          ≤ ‖MeasureTheory.charFun μ (-ω)‖ + ‖MeasureTheory.charFun ν (-ω)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hb μ _) (hb ν _)
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖), h1,
      norm_nonneg (MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω))]
  have hzero : (∫ ω, ‖MeasureTheory.charFun μ (-ω) - MeasureTheory.charFun ν (-ω)‖ ^ 2 ∂Λ) = 0 := by
    rw [← norm_meanEmbedding_sub_sq Λ hk μ ν, h, sub_self]
    simp
  -- full support means every nonempty open set has positive `Λ`-measure
  have hΛpos : Λ.IsOpenPosMeasure := ⟨fun U hU ⟨ω, hω⟩ =>
    ((MeasureTheory.Measure.mem_support_iff_forall ω).mp (hsupp ▸ Set.mem_univ ω) U
      (hU.mem_nhds hω)).ne'⟩
  ext t
  rw [← neg_neg t]
  have hD : MeasureTheory.charFun μ (-(-t)) - MeasureTheory.charFun ν (-(-t)) = 0 := by
    by_contra hD
    have hpos := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (μ := Λ) (x := -t)
      hcontf hfi (fun ω => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hD))
    rw [hzero] at hpos
    exact lt_irrefl _ hpos
  rw [neg_neg] at hD
  simpa only [neg_neg] using sub_eq_zero.mp hD

private lemma measure_map_neg_eq
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
      ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ) :
    Λ.map Neg.neg = Λ := by
  apply Measure.ext_of_charFun
  funext t
  have hreal : MeasureTheory.charFun Λ t = (kernelValue H 0 t : ℂ) := by
    simpa using (kernelValue_eq_charFun Λ hk 0 t).symm
  simpa only [neg_one_smul, MeasureTheory.charFun_neg, hreal, Complex.conj_ofReal] using
    MeasureTheory.charFun_map_smul (μ := Λ) (-1) t

private lemma neg_mem_support
    (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    (hΛ : Λ.map Neg.neg = Λ) (x : EuclideanSpace ℝ (Fin d)) :
    -x ∈ Λ.support ↔ x ∈ Λ.support := by
  have hmeas (ε : ℝ) : Λ (Metric.ball (-x) ε) = Λ (Metric.ball x ε) := by
    simpa only [hΛ, isometry_neg.preimage_ball] using
      Measure.map_apply (μ := Λ) measurable_neg (measurableSet_ball (x := -x) (ε := ε))
  rw [Metric.nhds_basis_ball.mem_measureSupport, Metric.nhds_basis_ball.mem_measureSupport]
  simp_rw [hmeas]

private lemma exists_bump_point
    (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    (hΛ : Λ.map Neg.neg = Λ) (hd : 0 < d)
    (hsupp : Λ.support ≠ Set.univ) :
    ∃ ω₁ : EuclideanSpace ℝ (Fin d), ω₁ ≠ 0 ∧
      ∃ r : ℝ, 0 < r ∧ r < ‖ω₁‖ / 2 ∧
        Metric.closedBall ω₁ r ⊆ Λ.supportᶜ ∧
        Metric.closedBall (-ω₁) r ⊆ Λ.supportᶜ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hU : IsOpen Λ.supportᶜ := Measure.isOpen_compl_support
  obtain ⟨ω₁, hω₁0, hω₁⟩ := (dense_compl_singleton (0 : EuclideanSpace ℝ (Fin d))).exists_mem_open
    hU (Set.nonempty_compl.mpr hsupp)
  change ω₁ ≠ 0 at hω₁0
  have hneg : -ω₁ ∈ Λ.supportᶜ := fun h => hω₁ ((neg_mem_support Λ hΛ ω₁).mp h)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hU ω₁ hω₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hU (-ω₁) hneg
  obtain ⟨r, hr, hlt⟩ := exists_between
    (lt_min (lt_min hr₁ hr₂) (half_pos (norm_pos_iff.mpr hω₁0)))
  rw [lt_min_iff, lt_min_iff] at hlt
  exact ⟨ω₁, hω₁0, r, hr, hlt.2, (Metric.closedBall_subset_ball hlt.1.1).trans hb₁,
    (Metric.closedBall_subset_ball hlt.1.2).trans hb₂⟩

private lemma exists_bump_theta
    (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    (ω₁ : EuclideanSpace ℝ (Fin d)) (hω₁0 : ω₁ ≠ 0)
    (r : ℝ) (hr : 0 < r) (hr2 : r < ‖ω₁‖ / 2)
    (hsub1 : Metric.closedBall ω₁ r ⊆ Λ.supportᶜ)
    (hsub2 : Metric.closedBall (-ω₁) r ⊆ Λ.supportᶜ) :
    ∃ θ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ (∀ ω, θ (-ω) = θ ω) ∧
      (∀ ω, 0 ≤ θ ω) ∧ θ ω₁ ≠ 0 ∧ θ 0 = 0 ∧ (∀ ω ∈ Λ.support, θ ω = 0) := by
  obtain ⟨b, hb_tsupp, hb_cs, hb_smooth, hb_range, hb_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (s := Metric.ball ω₁ r) (x := ω₁)
      (Metric.ball_mem_nhds ω₁ hr)
  have hb_nonneg : ∀ ω, 0 ≤ b ω := fun ω => (hb_range ⟨ω, rfl⟩).1
  have hsupp_closed : Function.support (fun ω => b ω + b (-ω)) ⊆
      Metric.closedBall ω₁ r ∪ Metric.closedBall (-ω₁) r := by
    intro ω hω
    rcases Function.support_add b (fun y => b (-y)) hω with h | h
    · exact Or.inl (Metric.ball_subset_closedBall (hb_tsupp (subset_closure h)))
    · right
      apply Metric.ball_subset_closedBall
      rw [Metric.mem_ball, ← dist_neg_neg ω (-ω₁), neg_neg]
      exact Metric.mem_ball.mp (hb_tsupp (subset_closure h))
  refine ⟨fun ω => b ω + b (-ω), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hb_smooth.add (hb_smooth.comp (by fun_prop))
  · exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall ..).union (isCompact_closedBall ..)) hsupp_closed
  · intro ω
    simp [add_comm]
  · intro ω
    exact add_nonneg (hb_nonneg ω) (hb_nonneg (-ω))
  · exact (add_pos_of_pos_of_nonneg (show 0 < b ω₁ by rw [hb_one]; exact zero_lt_one)
      (hb_nonneg (-ω₁))).ne'
  · by_contra hcon
    have hmem := hsupp_closed hcon
    simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_left, norm_neg, or_self] at hmem
    exact (hr2.trans (half_lt_self (norm_pos_iff.mpr hω₁0))).not_ge hmem
  · intro ω hω
    by_contra hcon
    rcases hsupp_closed hcon with hmem | hmem
    · exact (hsub1 hmem) hω
    · exact (hsub2 hmem) hω

private lemma schwartz_ratio_bound {d : ℕ}
    (S : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      |(2 * Real.pi) ^ d * (S x).re| ≤
        R * ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i) := by
  obtain ⟨C0, _, hC0⟩ := S.decay 0 0
  obtain ⟨C1, _, hC1⟩ := S.decay (2 * (d + 1)) 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hC0 hC1
  set M := max C0 C1 with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left (by positivity)
  have hS0 : ∀ x, ‖S x‖ ≤ M := fun x => (hC0 x).trans (le_max_left _ _)
  have hSk : ∀ x, ‖x‖ ^ (2 * (d + 1)) * ‖S x‖ ≤ M :=
    fun x => (hC1 x).trans (le_max_right _ _)
  have hkey : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖S x‖ * (1 + ‖x‖ ^ 2) ^ (d + 1) ≤ 2 ^ (d + 1) * M := by
    intro x
    rcases le_total ‖x‖ 1 with hx | hx
    · have h2 : (1 + ‖x‖ ^ 2) ^ (d + 1) ≤ 2 ^ (d + 1) := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [sq_nonneg ‖x‖, hx, norm_nonneg x]
      calc ‖S x‖ * (1 + ‖x‖ ^ 2) ^ (d + 1)
          ≤ M * 2 ^ (d + 1) :=
            mul_le_mul (hS0 x) h2 (by positivity) (by positivity)
        _ = 2 ^ (d + 1) * M := by ring
    · have hsq : (1 : ℝ) ≤ ‖x‖ ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := by simp
          _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
      have h3 : (1 + ‖x‖ ^ 2) ^ (d + 1) ≤ 2 ^ (d + 1) * ‖x‖ ^ (2 * (d + 1)) := by
        have h4 : (1 + ‖x‖ ^ 2) ≤ 2 * ‖x‖ ^ 2 := by linarith
        calc (1 + ‖x‖ ^ 2) ^ (d + 1) ≤ (2 * ‖x‖ ^ 2) ^ (d + 1) :=
              pow_le_pow_left₀ (by positivity) h4 _
          _ = 2 ^ (d + 1) * (‖x‖ ^ 2) ^ (d + 1) := by rw [mul_pow]
          _ = 2 ^ (d + 1) * ‖x‖ ^ (2 * (d + 1)) := by rw [← pow_mul]
      calc ‖S x‖ * (1 + ‖x‖ ^ 2) ^ (d + 1)
          ≤ ‖S x‖ * (2 ^ (d + 1) * ‖x‖ ^ (2 * (d + 1))) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = 2 ^ (d + 1) * (‖x‖ ^ (2 * (d + 1)) * ‖S x‖) := by ring
        _ ≤ 2 ^ (d + 1) * M :=
            mul_le_mul_of_nonneg_left (hSk x) (by positivity)
  have hprod : ∀ x : EuclideanSpace ℝ (Fin d),
      ∏ i : Fin d, (1 + (x i) ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ d := by
    intro x
    calc ∏ i : Fin d, (1 + (x i) ^ 2)
        ≤ ∏ _i : Fin d, (1 + ‖x‖ ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          apply add_le_add_right
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
      _ = (1 + ‖x‖ ^ 2) ^ d := by simp
  refine ⟨(2 * Real.pi) ^ d * 2 ^ (d + 1) * M * Real.pi ^ d, fun x => ?_⟩
  have hgform : (∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i)) =
      Real.pi⁻¹ ^ d * (∏ i : Fin d, (1 + (x i) ^ 2))⁻¹ := by
    calc ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i)
        = ∏ i : Fin d, (Real.pi⁻¹ * (1 + (x i) ^ 2)⁻¹) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [ProbabilityTheory.cauchyPDFReal_def]
          simp only [sub_zero, NNReal.coe_one, one_pow, mul_one]
          rw [add_comm]
      _ = Real.pi⁻¹ ^ d * ∏ i : Fin d, (1 + (x i) ^ 2)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ = Real.pi⁻¹ ^ d * (∏ i : Fin d, (1 + (x i) ^ 2))⁻¹ := by
          rw [Finset.prod_inv_distrib]
  have hgpos : 0 < ∏ i : Fin d, (1 + (x i) ^ 2) := by positivity
  have hPpos : (0:ℝ) < (1 + ‖x‖ ^ 2) ^ d := by positivity
  have hge : ((1 + ‖x‖ ^ 2) ^ d)⁻¹ ≤ (∏ i : Fin d, (1 + (x i) ^ 2))⁻¹ :=
    (inv_le_inv₀ hPpos hgpos).mpr (hprod x)
  have hSbound : ‖S x‖ ≤ 2 ^ (d + 1) * M * ((1 + ‖x‖ ^ 2) ^ (d + 1))⁻¹ := by
    have hpos1 : (0:ℝ) < (1 + ‖x‖ ^ 2) ^ (d + 1) := by positivity
    rw [le_mul_inv_iff₀ hpos1]
    exact hkey x
  have hfac : ((1 + ‖x‖ ^ 2) ^ d)⁻¹ * ((1 + ‖x‖ ^ 2))⁻¹ ≤
      (∏ i : Fin d, (1 + (x i) ^ 2))⁻¹ * 1 := by
    exact mul_le_mul hge (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ‖x‖)))
      (by positivity) (by positivity)
  have hpi : Real.pi ^ d * Real.pi⁻¹ ^ d = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  calc |(2 * Real.pi) ^ d * (S x).re|
      = (2 * Real.pi) ^ d * |(S x).re| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 * Real.pi) ^ d * ‖S x‖ := by
        gcongr
        exact Complex.abs_re_le_norm _
    _ ≤ (2 * Real.pi) ^ d * (2 ^ (d + 1) * M * ((1 + ‖x‖ ^ 2) ^ (d + 1))⁻¹) := by
        gcongr
    _ = (2 * Real.pi) ^ d * 2 ^ (d + 1) * M *
        (((1 + ‖x‖ ^ 2) ^ d)⁻¹ * ((1 + ‖x‖ ^ 2))⁻¹) := by
        simp only [pow_succ (1 + ‖x‖ ^ 2) d, mul_inv, mul_assoc]
    _ ≤ (2 * Real.pi) ^ d * 2 ^ (d + 1) * M *
        ((∏ i : Fin d, (1 + (x i) ^ 2))⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (2 * Real.pi) ^ d * 2 ^ (d + 1) * M * Real.pi ^ d *
        (Real.pi⁻¹ ^ d * (∏ i : Fin d, (1 + (x i) ^ 2))⁻¹) := by
        rw [mul_one, ← mul_assoc, mul_assoc _ (Real.pi ^ d), hpi, mul_one]
    _ = (2 * Real.pi) ^ d * 2 ^ (d + 1) * M * Real.pi ^ d *
        ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i) := by
        rw [hgform]

private lemma exists_perturbation
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hθdiff : ContDiff ℝ (⊤ : ℕ∞) θ) (hθcs : HasCompactSupport θ)
    (hθeven : ∀ ω, θ (-ω) = θ ω) (hθ0 : θ 0 = 0) :
    ∃ s : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous s ∧ Integrable s (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        ∫ x, ((s x : ℝ) : ℂ) * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
          (((2 * Real.pi) ^ d * θ ξ : ℝ) : ℂ)) ∧
      (∫ x, s x ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 ∧
      (∃ R : ℝ, ∀ x, |s x| ≤
        R * ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i)) := by
  classical
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hθ2diff : ContDiff ℝ (⊤ : ℕ∞)
      (fun ω : EuclideanSpace ℝ (Fin d) => θ ((2 * Real.pi) • ω)) :=
    hθdiff.comp (by fun_prop)
  have hθ2cs : HasCompactSupport (fun ω : EuclideanSpace ℝ (Fin d) =>
      θ ((2 * Real.pi) • ω)) := hθcs.comp_smul h2pi
  have hΘCdiff : ContDiff ℝ (⊤ : ℕ∞)
      (fun ω : EuclideanSpace ℝ (Fin d) => ((θ ((2 * Real.pi) • ω) : ℝ) : ℂ)) :=
    hθ2diff.continuousLinearMap_comp (RCLike.ofRealCLM (K := ℂ))
  have hΘCcs : HasCompactSupport
      (fun ω : EuclideanSpace ℝ (Fin d) => ((θ ((2 * Real.pi) • ω) : ℝ) : ℂ)) :=
    hθ2cs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  set Θ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    HasCompactSupport.toSchwartzMap hΘCcs hΘCdiff with hΘdef
  have hΘapply : ∀ ω : EuclideanSpace ℝ (Fin d),
      Θ ω = ((θ ((2 * Real.pi) • ω) : ℝ) : ℂ) := fun ω => rfl
  have hΘeven : ∀ ω : EuclideanSpace ℝ (Fin d), Θ (-ω) = Θ ω := by
    intro ω
    rw [hΘapply, hΘapply, smul_neg, hθeven]
  set S : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕⁻ Θ with hSdef
  have hSconj : ∀ x : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (S x) = S x := by
    intro x
    have hSeven : S (-x) = S x := by
      rw [hSdef, SchwartzMap.fourierInv_coe, Real.fourierInv_eq' (⇑Θ) (-x),
        Real.fourierInv_eq' (⇑Θ) x]
      rw [← integral_neg_eq_self _ volume]
      apply integral_congr_ae
      filter_upwards with v
      rw [hΘeven]
      congr 1
      rw [inner_neg_left, inner_neg_right, neg_neg]
    have hconj : (starRingEnd ℂ) (S x) = S (-x) := by
      rw [hSdef, SchwartzMap.fourierInv_coe, Real.fourierInv_eq' (⇑Θ) x,
        Real.fourierInv_eq' (⇑Θ) (-x), ← integral_conj]
      apply integral_congr_ae
      filter_upwards with v
      rw [smul_eq_mul, smul_eq_mul, map_mul, hΘapply]
      simp only [Complex.conj_ofReal]
      rw [← Complex.exp_conj]
      congr 1
      rw [inner_neg_right, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
    rw [hconj, hSeven]
  have hSeq (x) : S x = ((S x).re : ℂ) := (Complex.conj_eq_iff_re.mp (hSconj x)).symm
  set s : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (2 * Real.pi) ^ d * (S x).re with hsdef
  have hscont : Continuous s := by
    rw [hsdef]
    exact continuous_const.mul (Complex.continuous_re.comp S.continuous)
  have hsint : Integrable s (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [hsdef]
    exact (S.integrable.re).const_mul _
  have hFourierAll : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∫ x, ((s x : ℝ) : ℂ) * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
        (((2 * Real.pi) ^ d * θ ξ : ℝ) : ℂ) := by
    intro ξ
    have hη : ((2 * Real.pi : ℝ)) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    have hFourier : (∫ x, S x * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) =
        Θ (-((2 * Real.pi)⁻¹ • ξ)) := by
      have hstep : (∫ x, S x * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) =
          𝓕 (⇑S) (-((2 * Real.pi)⁻¹ • ξ)) := by
        rw [Real.fourier_eq']
        apply integral_congr_ae
        filter_upwards with x
        rw [smul_eq_mul, mul_comm]
        congr 1
        rw [inner_neg_right, inner_smul_right]
        congr 1
        push_cast
        rw [show (-2 * (Real.pi:ℂ)) * (-((2 * (Real.pi:ℂ))⁻¹ * (⟪x, ξ⟫_ℝ:ℂ))) =
            (⟪x, ξ⟫_ℝ:ℂ) by
          have hne : ((2:ℂ) * (Real.pi:ℂ)) ≠ 0 := by exact_mod_cast h2pi
          field_simp]
      rw [hstep, hSdef, SchwartzMap.fourierInv_coe]
      have hpair : 𝓕 (𝓕⁻ ⇑Θ) (-((2 * Real.pi)⁻¹ • ξ)) = Θ (-((2 * Real.pi)⁻¹ • ξ)) := by
        have h := congrArg (fun F : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ =>
            F (-((2 * Real.pi)⁻¹ • ξ)))
          (@FourierInvPair.fourier_fourierInv_eq
            (SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
            (SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) _ _ _ Θ)
        rwa [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] at h
      exact hpair
    have hΘξ : Θ (-((2 * Real.pi)⁻¹ • ξ)) = ((θ ξ : ℝ) : ℂ) := by
      rw [hΘapply, smul_neg, hη, hθeven]
    calc ∫ x, ((s x : ℝ) : ℂ) * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
        = ∫ x, (2 * Real.pi) ^ d * (S x * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hsdef]
          simp only
          rw [hSeq x]
          push_cast
          simp only [Complex.ofReal_re]
          ring
      _ = (2 * Real.pi) ^ d * ∫ x, S x * Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
          integral_const_mul _ _
      _ = (2 * Real.pi) ^ d * Θ (-((2 * Real.pi)⁻¹ • ξ)) := by rw [hFourier]
      _ = (((2 * Real.pi) ^ d * θ ξ : ℝ) : ℂ) := by
          rw [hΘξ]
          push_cast
          ring
  have hint0 : (∫ x, s x ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 := by
    simpa [hθ0, integral_complex_ofReal] using hFourierAll 0
  exact ⟨s, hscont, hsint, hFourierAll, hint0, schwartz_ratio_bound S⟩

private lemma not_isCharacteristic_of_support_ne_univ
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
      ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ)
    (hd : 0 < d) (hsupp : Λ.support ≠ Set.univ) :
    ¬ IsCharacteristic H := by
  intro hIsChar
  have hsymm := measure_map_neg_eq Λ hk
  obtain ⟨ω₁, hω₁0, r, hr, hr2, hsub1, hsub2⟩ := exists_bump_point Λ hsymm hd hsupp
  obtain ⟨θ, hθdiff, hθcs, hθeven, _hθnonneg, hθω₁, hθ0, hθsupp⟩ :=
    exists_bump_theta Λ ω₁ hω₁0 r hr hr2 hsub1 hsub2
  obtain ⟨s, hscont, hsint, hsfour, hsint0, ⟨R, hR⟩⟩ :=
    exists_perturbation θ hθdiff hθcs hθeven hθ0
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i) with hgdef
  have hgcont : Continuous g := by
    rw [hgdef]
    have hc : Continuous fun t : ℝ => ProbabilityTheory.cauchyPDFReal 0 1 t := by
      have heq : (fun t : ℝ => ProbabilityTheory.cauchyPDFReal 0 1 t) =
          fun t => Real.pi⁻¹ * ((t ^ 2 + 1)⁻¹) := by
        funext t
        rw [ProbabilityTheory.cauchyPDFReal_def]
        simp
      rw [heq]
      have h2 : Continuous fun t : ℝ => t ^ 2 + 1 := by fun_prop
      exact continuous_const.mul (h2.inv₀
        (fun t => ne_of_gt (by have h := sq_nonneg t; linarith)))
    exact continuous_list_prod (List.finRange d) fun i _ =>
      hc.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => x i)
  have hgpos : ∀ x : EuclideanSpace ℝ (Fin d), 0 < g x := by
    intro x
    rw [hgdef]
    apply Finset.prod_pos
    intro i _
    exact ProbabilityTheory.cauchyPDF_pos 0 (by norm_num) _
  have hgint : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [hgdef]
    have hPi : Integrable (fun y : Fin d → ℝ =>
        ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (y i))
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
      Integrable.fintype_prod (fun _ => ProbabilityTheory.integrable_cauchyPDFReal 0)
    have htr := (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      (g := fun x : EuclideanSpace ℝ (Fin d) =>
        ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i))
    exact htr.mp hPi
  have hgint1 : ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = 1 := by
    rw [hgdef]
    have htr : ∫ x : EuclideanSpace ℝ (Fin d),
        (∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ y : Fin d → ℝ, ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (y i)
          ∂(volume : Measure (Fin d → ℝ)) :=
      ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
        (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
        (fun x : EuclideanSpace ℝ (Fin d) =>
          ∏ i : Fin d, ProbabilityTheory.cauchyPDFReal 0 1 (x i))).symm
    rw [htr, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    have h1 : ∀ i : Fin d, (∫ x : ℝ, ProbabilityTheory.cauchyPDFReal 0 1 x
        ∂(volume : Measure ℝ)) = 1 :=
      fun _ => ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 (by norm_num)
    rw [Finset.prod_congr rfl (fun i _ => h1 i)]
    exact Finset.prod_const_one
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε * |s x| ≤ g x / 2 := by
    refine ⟨1 / (2 * (|R| + 1)), by positivity, fun x => ?_⟩
    have hR' : |s x| ≤ |R| * g x :=
      (hR x).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (le_of_lt (hgpos x)))
    have hpos2 : (0:ℝ) < 2 * (|R| + 1) := by positivity
    calc 1 / (2 * (|R| + 1)) * |s x|
        ≤ 1 / (2 * (|R| + 1)) * (|R| * g x) :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = (|R| / (2 * (|R| + 1))) * g x := by
          field_simp
      _ ≤ (1 / 2) * g x := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (hgpos x))
          rw [div_le_iff₀ hpos2]
          have := abs_nonneg R
          nlinarith
      _ = g x / 2 := by ring
  obtain ⟨ε, hεpos, hεbound⟩ := hε
  have hρpos : ∀ (c : ℝ), |c| ≤ ε → ∀ x : EuclideanSpace ℝ (Fin d),
      0 < g x + c * s x := by
    intro c hc x
    have h1 : |c * s x| ≤ g x / 2 := by
      calc |c * s x| = |c| * |s x| := abs_mul _ _
        _ ≤ ε * |s x| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ ≤ g x / 2 := hεbound x
    linarith [(abs_le.mp h1).1, hgpos x]
  have hρint : ∀ (c : ℝ), Integrable (fun x => g x + c * s x)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun c => hgint.add (hsint.const_mul c)
  have hρint1 : ∀ (c : ℝ), (∫ x, (g x + c * s x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) = 1 := by
    intro c
    rw [integral_add hgint (hsint.const_mul c), hgint1, integral_const_mul, hsint0,
      mul_zero, add_zero]
  have hρmeas : ∀ (c : ℝ), Measurable
      (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (g x + c * s x)) := by
    fun_prop
  -- characteristic functions of the perturbed measures
  have hchar : ∀ (c : ℝ), |c| ≤ ε → ∀ (t : EuclideanSpace ℝ (Fin d)),
      MeasureTheory.charFun
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun x => ENNReal.ofReal (g x + c * s x))) t =
        ∫ x, (((g x + c * s x : ℝ)) : ℂ) *
          Complex.exp (((⟪x, t⟫_ℝ : ℝ) : ℂ) * Complex.I)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro c hc t
    rw [MeasureTheory.charFun_apply,
      integral_withDensity_eq_integral_toReal_smul (hρmeas c)
        (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (le_of_lt (hρpos c hc x))]
    rw [Complex.real_smul]
  -- the two perturbed measures
  set μpos : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun x => ENNReal.ofReal (g x + ε * s x)) with hμposdef
  set μneg : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun x => ENNReal.ofReal (g x + (-ε) * s x)) with hμnegdef
  have hεabs : |ε| ≤ ε := by rw [abs_of_pos hεpos]
  have hεabs' : |-ε| ≤ ε := by rw [abs_neg, abs_of_pos hεpos]
  have hprob (c : ℝ) (hc : |c| ≤ ε) : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun x => ENNReal.ofReal (g x + c * s x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hρint c)
        (Filter.Eventually.of_forall fun x => (hρpos c hc x).le), hρint1, ENNReal.ofReal_one]
  have hprobPos : IsProbabilityMeasure μpos := hprob ε hεabs
  have hprobNeg : IsProbabilityMeasure μneg := hprob (-ε) hεabs'
  -- Compute the difference at every frequency, both on the support and at the bump center.
  have hint (c : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun x => ((g x + c * s x : ℝ) : ℂ) *
        Complex.exp (((⟪x, t⟫_ℝ : ℝ) : ℂ) * Complex.I))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine (hρint c).mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have hD (t : EuclideanSpace ℝ (Fin d)) :
      MeasureTheory.charFun μpos t - MeasureTheory.charFun μneg t =
        (2 * ε : ℂ) * (((2 * Real.pi) ^ d * θ t : ℝ) : ℂ) := by
    rw [hμposdef, hμnegdef, hchar ε hεabs, hchar (-ε) hεabs',
      ← integral_sub (hint ε t) (hint (-ε) t), ← hsfour t, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    push_cast
    ring
  have hemb : meanEmbedding H μpos = meanEmbedding H μneg := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_meanEmbedding_sub_sq Λ hk]
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := Λ)] with ω hω
    rw [hD, hθeven, hθsupp ω hω]
    simp
  have heq := hIsChar μpos μneg hprobPos hprobNeg (integrable_featureMap Λ hk μpos)
    (integrable_featureMap Λ hk μneg) hemb
  have hdiff := hD ω₁
  rw [heq, sub_self] at hdiff
  have hεne : (2 * ε : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hεpos.ne')
  exact mul_ne_zero hεne (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hθω₁)) hdiff.symm

end Helpers

/-- **Characterization of characteristic translation-invariant kernels** (Sriperumbudur,
Gretton, Fukumizu, Schölkopf and Lanckriet, *Hilbert space embeddings and metrics on probability
measures*, JMLR 11 (2010), Theorem 9). Let `d ≥ 1` and let `H` be a real RKHS on `ℝ^d`
whose kernel is `k(x, y) = ψ(x - y)` with `ψ(x) = ∫ exp(-i xᵀω) dΛ(ω)` for a finite Borel
measure `Λ`, so that `ψ` is a bounded continuous real positive-definite function
(equation (11)). Then `k` is characteristic if and only if the support of `Λ` is all of
`ℝ^d`. -/
theorem isCharacteristic_iff_support_eq_univ {d : ℕ} (hd : 0 < d) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure Λ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin d), (kernelValue H x y : ℂ) =
      ∫ ω, Complex.exp (-((⟪x - y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂Λ) :
    IsCharacteristic H ↔ Λ.support = Set.univ := by
  constructor
  · intro hchar
    by_contra hsupp
    exact not_isCharacteristic_of_support_ne_univ Λ hk hd hsupp hchar
  · intro hsupp μ ν _ _ hμ hν hemb
    have hcharFun := charFun_eq_of_support_eq_univ Λ hk hsupp μ ν hemb
    exact MeasureTheory.Measure.ext_of_charFun hcharFun


end MathlibExt.Probability.TranslationInvariantCharacteristicKernelWanted
