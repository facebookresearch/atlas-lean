/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.CylinderEnergy
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Weakly subharmonic functions on `ℝ × ℝ`

A function on `ℝ × ℝ` is called weakly subharmonic here if all its convolutions with smooth
non-negative kernels of compact support satisfy the sub-mean-value inequality on circles of radius
less than `1`. If the function is also locally integrable, its mollifications are smooth with
non-negative Laplacian and converge to it almost everywhere.
-/

@[expose] public section

open Set MeasureTheory Real Filter Topology Function
open scoped ContDiff

namespace ValueDistribution

-- Lebesgue measure on `ℝ × ℝ` is a Haar measure.
theorem isAddHaarMeasure_volume_prod : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

attribute [local instance] isAddHaarMeasure_volume_prod

/-- The convolution of `κ` and `w` on `ℝ × ℝ`. -/
noncomputable def conv (κ w : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := ∫ t, κ t * w (x - t)

theorem conv_eq_convolution (κ w : ℝ × ℝ → ℝ) :
    conv κ w = convolution κ w (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  ext x
  simp [conv, convolution_def]

/-- A function is weakly subharmonic if its convolutions with smooth non-negative kernels of compact
support satisfy the sub-mean-value inequality on circles of radius less than `1`. -/
def IsWeaklySubharmonic (w : ℝ × ℝ → ℝ) : Prop :=
  ∀ κ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ κ → HasCompactSupport κ → (∀ x, 0 ≤ κ x) →
    ∀ x r, 0 < r → r < 1 → conv κ w x ≤ circleMean (conv κ w) x r

/-- A sequence of bump functions about the origin with outer radius `1 / (n + 1)`. -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt <;> linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

/-- The mollifications of a function on `ℝ × ℝ`. -/
noncomputable def moll (n : ℕ) (w : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := conv ((bump n).normed volume) w

variable {w : ℝ × ℝ → ℝ}

theorem contDiff_moll (hw : LocallyIntegrable w) (n : ℕ) : ContDiff ℝ ∞ (moll n w) := by
  rw [moll, conv_eq_convolution]
  exact (bump n).hasCompactSupport_normed.contDiff_convolution_left _
    ((bump n).contDiff_normed (n := ⊤)) hw

theorem moll_periodic (hper : ∀ s θ, w (s, θ + 2 * π) = w (s, θ)) (n : ℕ) (s θ : ℝ) :
    moll n w (s, θ + 2 * π) = moll n w (s, θ) := by
  simp only [moll, conv]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have h1 : (s, θ + 2 * π) - t = (s - t.1, θ - t.2 + 2 * π) := by
    ext <;> simp
    ring
  have h2 : (s, θ) - t = (s - t.1, θ - t.2) := rfl
  simp only [h1, h2, hper]

theorem moll_mono_const {M s₀ s₁ : ℝ} (hbd : ∀ s θ, s₀ - 1 ≤ s → s ≤ s₁ + 1 → |w (s, θ)| ≤ M)
    (hw : LocallyIntegrable w) (n : ℕ) {s : ℝ} (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁) (θ : ℝ) :
    |moll n w (s, θ)| ≤ M := by
  have h1 : ∀ t : ℝ × ℝ, (bump n).normed volume t ≠ 0 → |w ((s, θ) - t)| ≤ M := by
    intro t ht
    have h2 : t ∈ Metric.ball (0 : ℝ × ℝ) (bump n).rOut := by
      rw [← (bump n).support_normed_eq (μ := volume)]
      exact ht
    have h3 : (bump n).rOut ≤ 1 := by
      simp only [bump]
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h4 := abs_lt.1 (h2.1.trans_le h3)
    exact hbd (s - t.1) (θ - t.2) (by linarith) (by linarith)
  have hint : Integrable (fun t ↦ (bump n).normed volume t * w ((s, θ) - t)) := by
    have := (bump n).hasCompactSupport_normed (μ := volume)
      |>.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (bump n).continuous_normed hw (s, θ)
    simpa [ConvolutionExistsAt] using this
  calc |moll n w (s, θ)| ≤ ∫ t, |(bump n).normed volume t * w ((s, θ) - t)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t, (bump n).normed volume t * M := by
        refine integral_mono hint.abs ((bump n).integrable_normed.mul_const M) fun t ↦ ?_
        simp only [abs_mul, abs_of_nonneg ((bump n).nonneg_normed t)]
        rcases eq_or_ne ((bump n).normed volume t) 0 with h | h
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (h1 t h) ((bump n).nonneg_normed t)
    _ = M := by rw [integral_mul_const, (bump n).integral_normed, one_mul]

theorem tendsto_moll_ae (hw : LocallyIntegrable w) :
    ∀ᵐ x, Tendsto (fun n ↦ moll n w x) atTop (𝓝 (w x)) := by
  have h1 : Tendsto (fun n ↦ (bump n).rOut) atTop (𝓝 0) := by
    simp only [bump]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn := by
    refine Eventually.of_forall fun n ↦ le_of_eq ?_
    simp only [bump]
    field_simp
  have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) h1 h2 hw
  filter_upwards [this] with x hx
  simpa only [moll, conv_eq_convolution] using hx

theorem laplacian_moll_nonneg (hw : LocallyIntegrable w) (hsub : IsWeaklySubharmonic w) (n : ℕ)
    (x : ℝ × ℝ) : 0 ≤ dx (dx (moll n w)) x + dy (dy (moll n w)) x :=
  dx_dx_add_dy_dy_nonneg (contDiff_moll hw n) one_pos fun r hr hr1 ↦
    hsub _ ((bump n).contDiff_normed (n := ⊤)) (bump n).hasCompactSupport_normed
      (bump n).nonneg_normed x r hr hr1

end ValueDistribution
