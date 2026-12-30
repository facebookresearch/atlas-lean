/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LineRepresentative
public import MathlibExt.Analysis.Complex.ValueDistribution.PlaneMollification
public import MathlibExt.Analysis.Complex.ValueDistribution.WeakLimit

import Mathlib.Tactic.Linarith

/-!
# The weak gradient of a weakly subharmonic function on a cylinder

A measurable function on `ℝ × ℝ` that is `2π`-periodic in the second variable, bounded on strips and
weakly subharmonic has square-integrable weak partial derivatives on compact cylinders and is
continuous along almost every coordinate line up to a null set. If the function is non-negative,
it also satisfies the energy inequality.
-/

@[expose] public section

open Set MeasureTheory Real Filter Topology Function
open scoped ContDiff

namespace ValueDistribution

attribute [local instance] isAddHaarMeasure_volume_prod

variable {w : ℝ × ℝ → ℝ}

/-- `w` is bounded on every strip `|s| ≤ S`. -/
def BoundedOnStrips (w : ℝ × ℝ → ℝ) : Prop := ∀ S : ℝ, ∃ M : ℝ, ∀ s θ, |s| ≤ S → |w (s, θ)| ≤ M

theorem BoundedOnStrips.locallyIntegrable (hbd : BoundedOnStrips w) (hw : Measurable w) :
    LocallyIntegrable w := by
  intro x
  obtain ⟨M, hM⟩ := hbd (|x.1| + 1)
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
  refine Measure.integrableOn_of_bounded (M := M)
    (isCompact_closedBall x 1).measure_lt_top.ne hw.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
  have h1 : |y.1 - x.1| ≤ 1 := by
    have h2 := Metric.mem_closedBall.1 hy
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h2
    exact h2.1
  refine hM y.1 y.2 ?_
  have h3 := abs_add_le (y.1 - x.1) x.1
  rw [sub_add_cancel] at h3
  linarith

/-- The compact cylinder `[-R, R] × [0, 4π]` (two periods). -/
noncomputable def cylinder (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 (4 * π)

theorem isCompact_cylinder (R : ℝ) : IsCompact (cylinder R) := isCompact_Icc.prod isCompact_Icc

theorem measurableSet_cylinder (R : ℝ) : MeasurableSet (cylinder R) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem isFiniteMeasure_cylinder (R : ℝ) : IsFiniteMeasure (volume.restrict (cylinder R)) :=
  ⟨by simpa using (isCompact_cylinder R).measure_lt_top⟩

attribute [local instance] isFiniteMeasure_cylinder

theorem volume_restrict_cylinder (R : ℝ) : volume.restrict (cylinder R) =
    (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc 0 (4 * π))) := by
  rw [Measure.prod_restrict]
  rfl

theorem memLp_cylinder {f : ℝ × ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    MemLp f 2 (volume.restrict (cylinder R)) := by
  obtain ⟨C, hC⟩ := (isCompact_cylinder R).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem (measurableSet_cylinder R)).mono fun x hx ↦ hC x hx)

/-- `gs` and `gθ` are weak partial derivatives of `w` on the cylinder `cylinder R`: they are
square-integrable, `gθ` is `2π`-periodic in the second variable, `w` agrees along almost every
coordinate line almost everywhere with a continuous primitive of `gs` or `gθ`, and, if `w ≥ 0`, the
integral of `χ s * (gs ^ 2 + gθ ^ 2)` over one period is at most half that of `χ'' s * w ^ 2` for
every twice continuously differentiable `χ ≥ 0` such that `χ` and `χ'` vanish at `-R` and `R`. -/
structure IsWeakGradient (w : ℝ × ℝ → ℝ) (R : ℝ) (gs gθ : ℝ × ℝ → ℝ) : Prop where
  stronglyMeasurable_fst : StronglyMeasurable gs
  stronglyMeasurable_snd : StronglyMeasurable gθ
  memLp_fst : MemLp gs 2 (volume.restrict (cylinder R))
  memLp_snd : MemLp gθ 2 (volume.restrict (cylinder R))
  periodic_snd : ∀ᵐ p ∂volume.restrict (Icc (-R) R ×ˢ Icc 0 (2 * π)),
    gθ (p.1, p.2 + 2 * π) = gθ p
  line_fst : ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)), ∃ c : ℝ → ℝ, ContinuousOn c (Icc (-R) R) ∧
    (∀ᵐ s ∂volume.restrict (Icc (-R) R), w (s, θ) = c s) ∧
    IntervalIntegrable (fun t ↦ gs (t, θ)) volume (-R) R ∧
    ∀ s ∈ Icc (-R) R, ∀ s' ∈ Icc (-R) R, c s' - c s = ∫ t in s..s', gs (t, θ)
  line_snd : ∀ᵐ s ∂volume.restrict (Icc (-R) R), ∃ c : ℝ → ℝ, ContinuousOn c (Icc 0 (4 * π)) ∧
    (∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)), w (s, θ) = c θ) ∧
    IntervalIntegrable (fun t ↦ gθ (s, t)) volume 0 (4 * π) ∧
    ∀ θ ∈ Icc 0 (4 * π), ∀ θ' ∈ Icc 0 (4 * π), c θ' - c θ = ∫ t in θ..θ', gθ (s, t)
  energy : (∀ p, 0 ≤ w p) → ∀ χ χ' χ'' : ℝ → ℝ, (∀ s, 0 ≤ χ s) → (∀ s, HasDerivAt χ (χ' s) s) →
    (∀ s, HasDerivAt χ' (χ'' s) s) → Continuous χ'' → χ (-R) = 0 → χ R = 0 → χ' (-R) = 0 →
    χ' R = 0 →
    ∫ p in Icc (-R) R ×ˢ Icc 0 (2 * π), χ p.1 * (gs p ^ 2 + gθ p ^ 2) ≤
      (1 / 2) * ∫ p in Icc (-R) R ×ˢ Icc 0 (2 * π), χ'' p.1 * w p ^ 2

-- Set integrals over rectangles as iterated integrals, first variable inside.
theorem integral_indicator_mul_eq_fst {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : Integrable f (volume.restrict (cylinder R))) {x x' : ℝ} (hx : -R ≤ x) (hxx' : x ≤ x')
    (hx' : x' ≤ R) {E : Set ℝ} (hE : MeasurableSet E) (hEJ : E ⊆ Icc 0 (4 * π)) :
    ∫ p in cylinder R, (Ioc x x' ×ˢ E).indicator 1 p * f p =
      ∫ y in E, ∫ t in x..x', f (t, y) := by
  have hS : MeasurableSet (Ioc x x' ×ˢ E) := measurableSet_Ioc.prod hE
  have hsub : Ioc x x' ×ˢ E ⊆ cylinder R :=
    prod_mono (fun t ht ↦ ⟨hx.trans ht.1.le, ht.2.trans hx'⟩) hEJ
  have h1 : (fun p ↦ (Ioc x x' ×ˢ E).indicator (1 : ℝ × ℝ → ℝ) p * f p) =
      (Ioc x x' ×ˢ E).indicator f := by
    ext p
    by_cases hp : p ∈ Ioc x x' ×ˢ E <;> simp [hp]
  rw [h1, setIntegral_indicator hS, inter_eq_right.2 hsub]
  have h2 : IntegrableOn f (Ioc x x' ×ˢ E) (volume.prod volume) := by
    have : IntegrableOn f (cylinder R) := hf
    exact this.mono_set hsub
  have h3 := setIntegral_prod_swap (μ := volume) (ν := volume) (Ioc x x') E f
  rw [Measure.volume_eq_prod, ← h3, setIntegral_prod (fun z ↦ f z.swap) h2.swap]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [intervalIntegral.integral_of_le hxx', Prod.swap_prod_mk]

-- Set integrals over rectangles as iterated integrals, second variable inside.
theorem integral_indicator_mul_eq_snd {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : Integrable f (volume.restrict (cylinder R))) {y y' : ℝ} (hy : 0 ≤ y) (hyy' : y ≤ y')
    (hy' : y' ≤ 4 * π) {E : Set ℝ} (hE : MeasurableSet E) (hEJ : E ⊆ Icc (-R) R) :
    ∫ p in cylinder R, (E ×ˢ Ioc y y').indicator 1 p * f p =
      ∫ s in E, ∫ t in y..y', f (s, t) := by
  have hS : MeasurableSet (E ×ˢ Ioc y y') := hE.prod measurableSet_Ioc
  have hsub : E ×ˢ Ioc y y' ⊆ cylinder R :=
    prod_mono hEJ (fun t ht ↦ ⟨hy.trans ht.1.le, ht.2.trans hy'⟩)
  have h1 : (fun p ↦ (E ×ˢ Ioc y y').indicator (1 : ℝ × ℝ → ℝ) p * f p) =
      (E ×ˢ Ioc y y').indicator f := by
    ext p
    by_cases hp : p ∈ E ×ˢ Ioc y y' <;> simp [hp]
  rw [h1, setIntegral_indicator hS, inter_eq_right.2 hsub]
  have h2 : IntegrableOn f (E ×ˢ Ioc y y') (volume.prod volume) := by
    have : IntegrableOn f (cylinder R) := hf
    exact this.mono_set hsub
  rw [Measure.volume_eq_prod, setIntegral_prod _ h2]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [intervalIntegral.integral_of_le hyy']

-- Integrals of continuous functions over rectangles as iterated integrals.
theorem setIntegral_rect_eq {f : ℝ × ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) :
    ∫ p in Icc a b ×ˢ Icc c d, f p = ∫ s in a..b, ∫ θ in c..d, f (s, θ) := by
  have h2 : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod _ h2, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

theorem dx_add_const (g : ℝ × ℝ → ℝ) (M : ℝ) : dx (fun p ↦ g p + M) = dx g := by
  ext p
  simp only [dx, fderiv_add_const]

theorem dy_add_const (g : ℝ × ℝ → ℝ) (M : ℝ) : dy (fun p ↦ g p + M) = dy g := by
  ext p
  simp only [dy, fderiv_add_const]

theorem dx_periodic {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {T : ℝ}
    (hper : ∀ s θ, g (s, θ + T) = g (s, θ)) (s θ : ℝ) : dx g (s, θ + T) = dx g (s, θ) := by
  have h1 := hasDerivAt_dx hg s (θ + T)
  simp only [hper] at h1
  exact h1.unique (hasDerivAt_dx hg s θ)

theorem dy_periodic {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {T : ℝ}
    (hper : ∀ s θ, g (s, θ + T) = g (s, θ)) (s θ : ℝ) : dy g (s, θ + T) = dy g (s, θ) := by
  have h2 := (hasDerivAt_dy hg s (θ + T)).comp_add_const θ T
  simp only [hper] at h2
  exact h2.unique (hasDerivAt_dy hg s θ)

-- The mollifications have uniformly bounded energy on `cylinder R`.
theorem exists_forall_energy_moll_le (hloc : LocallyIntegrable w) (hbd : BoundedOnStrips w)
    (hper : ∀ s θ, w (s, θ + 2 * π) = w (s, θ)) (hsub : IsWeaklySubharmonic w) {R : ℝ}
    (hR : 0 < R) :
    ∃ C, ∀ n, ∫ p in cylinder R, (dx (moll n w) p ^ 2 + dy (moll n w) p ^ 2) ≤ C := by
  obtain ⟨M, hM⟩ := hbd (R + 2)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by rw [abs_zero]; linarith))
  have hGM (n : ℕ) (s θ : ℝ) (hs : |s| ≤ R + 1) : |moll n w (s, θ)| ≤ M := by
    have h1 := abs_le.1 hs
    refine moll_mono_const (s₀ := -(R + 1)) (s₁ := R + 1) (fun s θ h2 h3 ↦ hM s θ ?_) hloc n
      h1.1 h1.2 θ
    rw [abs_le]
    constructor <;> linarith
  let φ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ1 (s : ℝ) : HasDerivAt φ (deriv φ s) s :=
    (hφ.differentiable (by simp) s).hasDerivAt
  have hφ' : ContDiff ℝ ∞ (deriv φ) := by
    have h : ContDiff ℝ (∞ + 1) φ := by simpa using hφ
    exact h.deriv'
  have hφ2 (s : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    (hφ'.differentiable (by simp) s).hasDerivAt
  have hφc : Continuous (deriv (deriv φ)) := by
    have h : ContDiff ℝ (∞ + 1) (deriv φ) := by simpa using hφ'
    exact h.deriv'.continuous
  have hz (s : ℝ) (hs : R + 1 ≤ |s|) : φ s = 0 := by
    refine φ.zero_of_le_dist ?_
    simpa [Real.dist_eq] using hs
  have hz' (s : ℝ) (hs : R + 1 ≤ |s|) : deriv φ s = 0 := by
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t ↦ ?_)
    rw [hz s hs]
    exact φ.nonneg
  have hone (s : ℝ) (hs : |s| ≤ R) : φ s = 1 := by
    refine φ.one_of_mem_closedBall ?_
    simpa [Real.dist_eq] using hs
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).exists_bound_of_continuousOn
    hφc.continuousOn
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 ⟨by linarith, by linarith⟩)
  have habs1 : R + 1 ≤ |(-(R + 1))| := by rw [abs_neg]; exact le_abs_self _
  have habs2 : R + 1 ≤ |R + 1| := le_abs_self _
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  refine ⟨2 * ((1 / 2) * ((R + 1 + (R + 1)) * (2 * π * (C₀ * (2 * M) ^ 2)))), fun n ↦ ?_⟩
  have hGs := contDiff_moll hloc n
  have hgs : ContDiff ℝ ∞ fun p ↦ moll n w p + M := hGs.add contDiff_const
  have cG := hGs.continuous
  have c1 := (contDiff_dx hGs).continuous
  have c2 := (contDiff_dy hGs).continuous
  have hen := integral_mul_grad_sq_le_of_contDiff hgs
    (fun s θ ↦ by rw [moll_periodic hper]) (χ := φ) (χ' := deriv φ) (χ'' := deriv (deriv φ))
    (fun s ↦ φ.nonneg) hφ1 hφ2 hφc (fun s θ hs ↦ by
      rw [dx_add_const, dy_add_const]
      refine mul_nonneg ?_ (laplacian_moll_nonneg hloc hsub n _)
      have h1 : |s| ≤ R + 1 := by
        by_contra! h
        exact hs (hz s h.le)
      linarith [(abs_le.1 (hGM n s θ h1)).1])
    (a := -(R + 1)) (b := R + 1) (by linarith) (hz _ habs1) (hz _ habs2) (hz' _ habs1)
    (hz' _ habs2)
  rw [dx_add_const, dy_add_const] at hen
  -- the right-hand side is bounded
  have hrhs : ∫ s in -(R + 1)..R + 1, ∫ θ in 0..2 * π,
      deriv (deriv φ) s * (moll n w (s, θ) + M) ^ 2 ≤
        (R + 1 + (R + 1)) * (2 * π * (C₀ * (2 * M) ^ 2)) := by
    have h1 : ∀ s ∈ Icc (-(R + 1)) (R + 1), ∫ θ in 0..2 * π,
        deriv (deriv φ) s * (moll n w (s, θ) + M) ^ 2 ≤ 2 * π * (C₀ * (2 * M) ^ 2) := by
      intro s hs
      have h2 : ∀ θ ∈ Icc 0 (2 * π), deriv (deriv φ) s * (moll n w (s, θ) + M) ^ 2 ≤
          C₀ * (2 * M) ^ 2 := by
        intro θ _
        have h3 := abs_le.1 (hGM n s θ (abs_le.2 ⟨by linarith [hs.1], hs.2⟩))
        have h4 := le_of_abs_le (hC₀ s hs)
        exact mul_le_mul h4 (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) hC₀0
      calc _ ≤ ∫ _ in 0..2 * π, C₀ * (2 * M) ^ 2 :=
            intervalIntegral.integral_mono_on h2π (Continuous.intervalIntegrable (by fun_prop) _ _)
              (continuous_const.intervalIntegrable _ _) h2
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc _ ≤ ∫ _ in -(R + 1)..R + 1, 2 * π * (C₀ * (2 * M) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_
            (continuous_const.intervalIntegrable _ _) h1
          exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun s θ ↦ deriv (deriv φ) s * (moll n w (s, θ) + M) ^ 2)
            (by simp only [uncurry_def]; fun_prop) _ _).intervalIntegrable _ _
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
  -- the left-hand side dominates the energy on `cylinder R`
  have hF : Continuous fun p ↦ dx (moll n w) p ^ 2 + dy (moll n w) p ^ 2 := by fun_prop
  have hdouble (s : ℝ) : ∫ θ in 0..4 * π, (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) =
      2 * ∫ θ in 0..2 * π, (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) := by
    have hp : Function.Periodic
        (fun θ ↦ dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) (2 * π) := by
      intro θ
      simp only [dx_periodic hGs (moll_periodic hper n), dy_periodic hGs (moll_periodic hper n)]
    have h1 := hp.intervalIntegral_add_zsmul_eq 2 0
      (fun a b ↦ Continuous.intervalIntegrable (by fun_prop) a b)
    simp only [zero_add] at h1
    have h2 : (2 : ℤ) • (2 * π) = 4 * π := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h2] at h1
    rw [h1, zsmul_eq_mul]
    push_cast
    rfl
  have hle : ∫ s in -R..R, ∫ θ in 0..2 * π,
      (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) ≤
      ∫ s in -(R + 1)..R + 1, ∫ θ in 0..2 * π,
        φ s * (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) := by
    have cφ : Continuous φ := hφ.continuous
    have hcont : Continuous fun s ↦ ∫ θ in 0..2 * π,
        φ s * (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ ↦ φ s * (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2))
        (by simp only [uncurry_def]; fun_prop) _ _
    calc _ = ∫ s in -R..R, ∫ θ in 0..2 * π,
          φ s * (dx (moll n w) (s, θ) ^ 2 + dy (moll n w) (s, θ) ^ 2) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (by linarith)] at hs
          simp only [hone s (abs_le.2 hs), one_mul]
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
            (Eventually.of_forall fun s ↦ ?_) (hcont.intervalIntegrable _ _)
          exact intervalIntegral.integral_nonneg h2π fun θ _ ↦
            mul_nonneg φ.nonneg (by positivity)
  rw [cylinder, setIntegral_rect_eq hF (by linarith) (by positivity)]
  simp only [hdouble]
  rw [intervalIntegral.integral_const_mul]
  linarith

theorem moll_nonneg (hw0 : ∀ p, 0 ≤ w p) (n : ℕ) (p : ℝ × ℝ) : 0 ≤ moll n w p :=
  integral_nonneg fun _ ↦ mul_nonneg ((bump n).nonneg_normed _) (hw0 _)

theorem measurePreserving_add_period (T : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + T)) := by
  have h := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) ((0, T) : ℝ × ℝ)
  convert h using 1
  ext p <;> simp

/-- **Weak gradients.** A measurable function on `ℝ × ℝ` that is bounded on strips, `2π`-periodic in
the second variable and weakly subharmonic has a weak gradient on every compact cylinder. -/
theorem exists_isWeakGradient (hw : Measurable w) (hbd : BoundedOnStrips w)
    (hper : ∀ s θ, w (s, θ + 2 * π) = w (s, θ)) (hsub : IsWeaklySubharmonic w) {R : ℝ}
    (hR : 0 < R) : ∃ gs gθ, IsWeakGradient w R gs gθ := by
  have hloc := hbd.locallyIntegrable hw
  have hGs (n : ℕ) : ContDiff ℝ ∞ (moll n w) := contDiff_moll hloc n
  have cG (n : ℕ) := (hGs n).continuous
  have c1 (n : ℕ) := (contDiff_dx (hGs n)).continuous
  have c2 (n : ℕ) := (contDiff_dy (hGs n)).continuous
  obtain ⟨M, hM⟩ := hbd (R + 1)
  have hGM (n : ℕ) (s θ : ℝ) (hs : s ∈ Icc (-R) R) : |moll n w (s, θ)| ≤ M := by
    refine moll_mono_const (s₀ := -R) (s₁ := R) (fun s θ h2 h3 ↦ hM s θ ?_) hloc n hs.1 hs.2 θ
    rw [abs_le]
    constructor <;> linarith
  have h4π : (0 : ℝ) < 4 * π := by positivity
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨C, hC⟩ := exists_forall_energy_moll_le hloc hbd hper hsub hR
  have hsq {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      Integrable (fun p ↦ f p ^ 2) (volume.restrict (cylinder R)) :=
    (memLp_cylinder hf R).integrable_sq
  have hC1 (n : ℕ) : ∫ p in cylinder R, dx (moll n w) p ^ 2 ≤ C := by
    refine le_trans (integral_mono (hsq (c1 n)) ((hsq (c1 n)).add (hsq (c2 n))) fun p ↦ ?_) (hC n)
    simp only [Pi.add_apply]
    linarith [sq_nonneg (dy (moll n w) p)]
  have hC2 (n : ℕ) : ∫ p in cylinder R, dy (moll n w) p ^ 2 ≤ C := by
    refine le_trans (integral_mono (hsq (c2 n)) ((hsq (c1 n)).add (hsq (c2 n))) fun p ↦ ?_) (hC n)
    simp only [Pi.add_apply]
    linarith [sq_nonneg (dx (moll n w) p)]
  -- weak limits of the partial derivatives of the mollifications
  set l : Ultrafilter ℕ := hyperfilter ℕ with hl
  have hlat : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨gs₀, hgs₀, hlims₀⟩ :=
    exists_memLp_tendsto_integral_mul (fun n ↦ memLp_cylinder (c1 n) R) hC1 l
  obtain ⟨gθ₀, hgθ₀, hlimθ₀⟩ :=
    exists_memLp_tendsto_integral_mul (fun n ↦ memLp_cylinder (c2 n) R) hC2 l
  set gs := hgs₀.aestronglyMeasurable.mk gs₀ with hgsdef
  set gθ := hgθ₀.aestronglyMeasurable.mk gθ₀ with hgθdef
  have hgsm : StronglyMeasurable gs := hgs₀.aestronglyMeasurable.stronglyMeasurable_mk
  have hgθm : StronglyMeasurable gθ := hgθ₀.aestronglyMeasurable.stronglyMeasurable_mk
  have hgsae : gs₀ =ᵐ[volume.restrict (cylinder R)] gs := hgs₀.aestronglyMeasurable.ae_eq_mk
  have hgθae : gθ₀ =ᵐ[volume.restrict (cylinder R)] gθ := hgθ₀.aestronglyMeasurable.ae_eq_mk
  have hgs : MemLp gs 2 (volume.restrict (cylinder R)) := (memLp_congr_ae hgsae).1 hgs₀
  have hgθ : MemLp gθ 2 (volume.restrict (cylinder R)) := (memLp_congr_ae hgθae).1 hgθ₀
  have hlims (φ : ℝ × ℝ → ℝ) (hφ : MemLp φ 2 (volume.restrict (cylinder R))) :
      Tendsto (fun n ↦ ∫ p in cylinder R, φ p * dx (moll n w) p) l
        (𝓝 (∫ p in cylinder R, φ p * gs p)) := by
    have e : ∫ p in cylinder R, φ p * gs p = ∫ p in cylinder R, φ p * gs₀ p :=
      integral_congr_ae (hgsae.mono fun p hp ↦ by simp only [hp])
    rw [e]
    exact hlims₀ φ hφ
  have hlimθ (φ : ℝ × ℝ → ℝ) (hφ : MemLp φ 2 (volume.restrict (cylinder R))) :
      Tendsto (fun n ↦ ∫ p in cylinder R, φ p * dy (moll n w) p) l
        (𝓝 (∫ p in cylinder R, φ p * gθ p)) := by
    have e : ∫ p in cylinder R, φ p * gθ p = ∫ p in cylinder R, φ p * gθ₀ p :=
      integral_congr_ae (hgθae.mono fun p hp ↦ by simp only [hp])
    rw [e]
    exact hlimθ₀ φ hφ
  have hgsi : Integrable gs (volume.restrict (cylinder R)) := hgs.integrable one_le_two
  have hgθi : Integrable gθ (volume.restrict (cylinder R)) := hgθ.integrable one_le_two
  have hc1i (n : ℕ) : Integrable (dx (moll n w)) (volume.restrict (cylinder R)) :=
    (memLp_cylinder (c1 n) R).integrable one_le_two
  have hc2i (n : ℕ) : Integrable (dy (moll n w)) (volume.restrict (cylinder R)) :=
    (memLp_cylinder (c2 n) R).integrable one_le_two
  have hind {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
      MemLp (S.indicator (1 : ℝ × ℝ → ℝ)) 2 (volume.restrict (cylinder R)) :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (.inr (measure_ne_top _ _))
  have hae : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n ↦ moll n w p) atTop (𝓝 (w p)) := tendsto_moll_ae hloc
  refine ⟨gs, gθ, hgsm, hgθm, hgs, hgθ, ?_, ?_, ?_, ?_⟩
  · -- periodicity of the derivative in the second variable
    set S₀ : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 (2 * π) with hS₀
    have hS₀m : MeasurableSet S₀ := measurableSet_Icc.prod measurableSet_Icc
    have hS₀c : S₀ ⊆ cylinder R :=
      prod_mono_right (Icc_subset_Icc_right (by linarith))
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + 2 * π)
    have hT : MeasurePreserving T := measurePreserving_add_period (2 * π)
    have hTe : MeasurableEmbedding T := by
      have h := measurableEmbedding_addRight ((0, 2 * π) : ℝ × ℝ)
      convert h using 1
      ext p <;> simp [T]
    have hTc : T '' S₀ ⊆ cylinder R := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp.1, by simp only [T]; linarith [hp.2.1], by simp only [T]; linarith [hp.2.2]⟩
    have hshift (f : ℝ × ℝ → ℝ) (F : Set (ℝ × ℝ)) :
        ∫ p in T '' F, f p = ∫ p in F, f (T p) := by
      rw [← hT.setIntegral_preimage_emb hTe, preimage_image_eq _ hTe.injective]
    have hi1 : Integrable (fun p ↦ gθ (T p)) (volume.restrict S₀) := by
      have h1 : IntegrableOn gθ (T '' S₀) :=
        (show IntegrableOn gθ (cylinder R) volume from hgθi).mono_set hTc
      exact (hT.integrableOn_image hTe).1 h1
    have hi2 : Integrable gθ (volume.restrict S₀) :=
      (show IntegrableOn gθ (cylinder R) volume from hgθi).mono_set hS₀c
    refine hi1.ae_eq_of_forall_setIntegral_eq _ _ hi2 fun E hE _ ↦ ?_
    rw [Measure.restrict_restrict hE]
    set F := E ∩ S₀ with hF
    have hFm : MeasurableSet F := hE.inter hS₀m
    have hFS : F ⊆ S₀ := inter_subset_right
    have hTFm : MeasurableSet (T '' F) := hTe.measurableSet_image.2 hFm
    have hset (f : ℝ × ℝ → ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hSc : S ⊆ cylinder R) :
        ∫ p in cylinder R, S.indicator 1 p * f p = ∫ p in S, f p := by
      have h1 : (fun p ↦ S.indicator (1 : ℝ × ℝ → ℝ) p * f p) = S.indicator f := by
        ext p
        by_cases hp : p ∈ S <;> simp [hp]
      rw [h1, setIntegral_indicator hS, inter_eq_right.2 hSc]
    have h1 := hlimθ _ (hind hTFm)
    have h2 := hlimθ _ (hind hFm)
    simp only [hset _ hTFm ((image_mono hFS).trans hTc), hset _ hFm (hFS.trans hS₀c),
      hshift] at h1 h2
    refine tendsto_nhds_unique (h1.congr fun n ↦ ?_) h2
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    exact dy_periodic (hGs n) (moll_periodic hper n) p.1 p.2
  · -- lines in the first variable
    have hgi := hgsi
    rw [volume_restrict_cylinder] at hgi
    have hae' : ∀ᵐ s ∂volume.restrict (Icc (-R) R), ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)),
        Tendsto (fun n ↦ moll n w (s, θ)) atTop (𝓝 (w (s, θ))) := by
      have h1 := ae_restrict_of_ae (s := cylinder R) hae
      rw [volume_restrict_cylinder] at h1
      exact Measure.ae_ae_of_ae_prod h1
    refine ae_exists_continuousOn_line (a := -R) (b := R) (by linarith) measurableSet_Icc
      measure_Icc_lt_top.ne (G := fun n s θ ↦ moll n w (s, θ))
      (G' := fun n s θ ↦ dx (moll n w) (s, θ))
      (fun n θ s ↦ hasDerivAt_dx (hGs n) s θ) cG c1 (fun n s hs θ _ ↦ hGM n s θ hs)
      (w := fun s θ ↦ w (s, θ)) (g := fun s θ ↦ gs (s, θ)) hw hgsm hgi hae' hlat ?_
    intro x x' hx hxx' hx' E hE hEJ
    have h1 := hlims _ (hind (measurableSet_Ioc.prod hE) (S := Ioc x x' ×ˢ E))
    simpa only [integral_indicator_mul_eq_fst (hc1i _) hx hxx' hx' hE hEJ,
      integral_indicator_mul_eq_fst hgsi hx hxx' hx' hE hEJ] using h1
  · -- lines in the second variable
    have hswap := Measure.measurePreserving_swap (μ := volume.restrict (Icc (0 : ℝ) (4 * π)))
      (ν := volume.restrict (Icc (-R) R))
    have hgi : Integrable (uncurry fun θ s ↦ gθ (s, θ))
        ((volume.restrict (Icc 0 (4 * π))).prod (volume.restrict (Icc (-R) R))) := by
      have h1 := hgθi
      rw [volume_restrict_cylinder] at h1
      exact h1.swap
    have hae' : ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)), ∀ᵐ s ∂volume.restrict (Icc (-R) R),
        Tendsto (fun n ↦ moll n w (s, θ)) atTop (𝓝 (w (s, θ))) := by
      have h1 := ae_restrict_of_ae (s := cylinder R) hae
      rw [volume_restrict_cylinder] at h1
      exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae h1)
    refine ae_exists_continuousOn_line (a := 0) (b := 4 * π) h4π measurableSet_Icc
      measure_Icc_lt_top.ne (G := fun n θ s ↦ moll n w (s, θ))
      (G' := fun n θ s ↦ dy (moll n w) (s, θ))
      (fun n s θ ↦ hasDerivAt_dy (hGs n) s θ) (fun n ↦ (cG n).comp continuous_swap)
      (fun n ↦ (c2 n).comp continuous_swap) (M := M) (fun n θ _ s hs ↦ hGM n s θ hs)
      (w := fun θ s ↦ w (s, θ)) (g := fun θ s ↦ gθ (s, θ)) (hw.comp measurable_swap)
      (hgθm.comp_measurable measurable_swap) hgi hae' hlat ?_
    intro y y' hy hyy' hy' E hE hEJ
    have h1 := hlimθ _ (hind (hE.prod measurableSet_Ioc) (S := E ×ˢ Ioc y y'))
    simpa only [integral_indicator_mul_eq_snd (hc2i _) hy hyy' hy' hE hEJ,
      integral_indicator_mul_eq_snd hgθi hy hyy' hy' hE hEJ] using h1
  · -- the energy inequality, by lower semicontinuity
    intro hw0 χ χ' χ'' hχ0 hχ1 hχ2 hχc hχa hχb hχ'a hχ'b
    set S₀ : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 (2 * π) with hS₀
    have hS₀m : MeasurableSet S₀ := measurableSet_Icc.prod measurableSet_Icc
    have hS₀c : S₀ ⊆ cylinder R :=
      prod_mono_right (Icc_subset_Icc_right (by linarith))
    have hS₀fin : IsFiniteMeasure (volume.restrict S₀) :=
      isFiniteMeasure_of_le _ (Measure.restrict_mono_set volume hS₀c)
    have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s ↦ (hχ1 s).continuousAt
    have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) hS₀c
    have hgs' : MemLp gs 2 (volume.restrict S₀) := hgs.mono_measure hres
    have hgθ' : MemLp gθ 2 (volume.restrict S₀) := hgθ.mono_measure hres
    have hd1 (n : ℕ) : MemLp (dx (moll n w)) 2 (volume.restrict S₀) :=
      (memLp_cylinder (c1 n) R).mono_measure hres
    have hd2 (n : ℕ) : MemLp (dy (moll n w)) 2 (volume.restrict S₀) :=
      (memLp_cylinder (c2 n) R).mono_measure hres
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      cχ.continuousOn
    obtain ⟨B'', hB''⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hχc.continuousOn
    have hbdd : ∀ᵐ p ∂volume.restrict S₀, ‖χ p.1‖ ≤ B :=
      (ae_restrict_mem hS₀m).mono fun p hp ↦ hB p.1 hp.1
    have hχm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ χ p.1) (volume.restrict S₀) :=
      (cχ.comp continuous_fst).aestronglyMeasurable
    have hmul {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict S₀))
        (hg : MemLp g 2 (volume.restrict S₀)) :
        Integrable (fun p ↦ χ p.1 * (f p * g p)) (volume.restrict S₀) :=
      (hf.integrable_mul hg).bdd_mul hχm hbdd
    have hsmooth (n : ℕ) :
        ∫ p in S₀, χ p.1 * (dx (moll n w) p ^ 2 + dy (moll n w) p ^ 2) ≤
          (1 / 2) * ∫ p in S₀, χ'' p.1 * moll n w p ^ 2 := by
      have e1 : Continuous fun p : ℝ × ℝ ↦
          χ p.1 * (dx (moll n w) p ^ 2 + dy (moll n w) p ^ 2) := by
        have := c1 n
        have := c2 n
        fun_prop
      have e2 : Continuous fun p : ℝ × ℝ ↦ χ'' p.1 * moll n w p ^ 2 := by
        have := cG n
        fun_prop
      rw [hS₀, setIntegral_rect_eq e1 (by linarith) h2π.le,
        setIntegral_rect_eq e2 (by linarith) h2π.le]
      exact integral_mul_grad_sq_le_of_contDiff (hGs n) (moll_periodic hper n) hχ0 hχ1 hχ2 hχc
        (fun s θ _ ↦ mul_nonneg (moll_nonneg hw0 n _) (laplacian_moll_nonneg hloc hsub n _))
        (by linarith) hχa hχb hχ'a hχ'b
    have hrhs : Tendsto (fun n ↦ (1 / 2) * ∫ p in S₀, χ'' p.1 * moll n w p ^ 2) l
        (𝓝 ((1 / 2) * ∫ p in S₀, χ'' p.1 * w p ^ 2)) := by
      refine (Tendsto.const_mul _ ?_).mono_left hlat
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B'' * M ^ 2) (fun n ↦ ?_)
        (integrable_const _) (fun n ↦ ?_) ?_
      · exact ((hχc.comp continuous_fst).mul ((cG n).pow 2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hS₀m] with p hp
        rw [norm_mul, norm_pow, Real.norm_eq_abs (moll n w p)]
        exact mul_le_mul (hB'' p.1 hp.1) (pow_le_pow_left₀ (abs_nonneg _) (hGM n p.1 p.2 hp.1) 2)
          (by positivity) ((norm_nonneg _).trans (hB'' p.1 hp.1))
      · filter_upwards [ae_restrict_of_ae hae] with p hp
        exact (hp.pow 2).const_mul _
    -- the test functions `χ gs` and `χ gθ`, cut off outside `S₀`
    have htest {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (cylinder R))) :
        MemLp (S₀.indicator fun p ↦ χ p.1 * g p) 2 (volume.restrict (cylinder R)) := by
      refine MemLp.indicator hS₀m.nullMeasurableSet ?_
      refine hg.of_le_mul (c := B) ((cχ.comp continuous_fst).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_cylinder R)] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB p.1 hp.1) (norm_nonneg _)
    have hcut (g f : ℝ × ℝ → ℝ) :
        ∫ p in cylinder R, (S₀.indicator fun p ↦ χ p.1 * g p) p * f p =
          ∫ p in S₀, χ p.1 * (g p * f p) := by
      have h1 : (fun p ↦ (S₀.indicator fun p ↦ χ p.1 * g p) p * f p) =
          S₀.indicator fun p ↦ χ p.1 * (g p * f p) := by
        ext p
        by_cases hp : p ∈ S₀ <;> simp [hp, mul_assoc]
      rw [h1, setIntegral_indicator hS₀m, inter_eq_right.2 hS₀c]
    have h1 := hlims _ (htest hgs)
    have h2 := hlimθ _ (htest hgθ)
    simp only [hcut] at h1 h2
    have h3 : Tendsto (fun n ↦ 2 * (∫ p in S₀, χ p.1 * (gs p * dx (moll n w) p)) +
        2 * (∫ p in S₀, χ p.1 * (gθ p * dy (moll n w) p)) -
          ∫ p in S₀, χ p.1 * (gs p ^ 2 + gθ p ^ 2)) l
        (𝓝 (2 * (∫ p in S₀, χ p.1 * (gs p * gs p)) + 2 * (∫ p in S₀, χ p.1 * (gθ p * gθ p)) -
          ∫ p in S₀, χ p.1 * (gs p ^ 2 + gθ p ^ 2))) :=
      ((h1.const_mul 2).add (h2.const_mul 2)).sub tendsto_const_nhds
    have hsplit : ∫ p in S₀, χ p.1 * (gs p ^ 2 + gθ p ^ 2) =
        (∫ p in S₀, χ p.1 * (gs p * gs p)) + ∫ p in S₀, χ p.1 * (gθ p * gθ p) := by
      rw [← integral_add (hmul hgs' hgs') (hmul hgθ' hgθ')]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp only
      ring
    have h4 : 2 * (∫ p in S₀, χ p.1 * (gs p * gs p)) + 2 * (∫ p in S₀, χ p.1 * (gθ p * gθ p)) -
          ∫ p in S₀, χ p.1 * (gs p ^ 2 + gθ p ^ 2) =
        ∫ p in S₀, χ p.1 * (gs p ^ 2 + gθ p ^ 2) := by
      rw [hsplit]
      ring
    rw [h4] at h3
    refine le_of_tendsto_of_tendsto' h3 hrhs fun n ↦ (le_trans ?_ (hsmooth n))
    have i1 := (hmul hgs' (hd1 n)).const_mul 2
    have i2 := (hmul hgθ' (hd2 n)).const_mul 2
    have i3 : Integrable (fun p ↦ χ p.1 * (gs p ^ 2 + gθ p ^ 2)) (volume.restrict S₀) := by
      refine ((hmul hgs' hgs').add (hmul hgθ' hgθ')).congr (Eventually.of_forall fun p ↦ ?_)
      simp only [Pi.add_apply]
      ring
    have i4 : Integrable (fun p ↦ χ p.1 * (dx (moll n w) p ^ 2 + dy (moll n w) p ^ 2))
        (volume.restrict S₀) := by
      refine ((hmul (hd1 n) (hd1 n)).add (hmul (hd2 n) (hd2 n))).congr
        (Eventually.of_forall fun p ↦ ?_)
      simp only [Pi.add_apply]
      ring
    have i5 : Integrable (fun p ↦ 2 * (χ p.1 * (gs p * dx (moll n w) p)) +
        2 * (χ p.1 * (gθ p * dy (moll n w) p))) (volume.restrict S₀) := i1.add i2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i5 i3]
    refine integral_mono (i5.sub i3) i4 fun p ↦ ?_
    simp only
    nlinarith [mul_nonneg (hχ0 p.1) (sq_nonneg (gs p - dx (moll n w) p)),
      mul_nonneg (hχ0 p.1) (sq_nonneg (gθ p - dy (moll n w) p))]

end ValueDistribution
