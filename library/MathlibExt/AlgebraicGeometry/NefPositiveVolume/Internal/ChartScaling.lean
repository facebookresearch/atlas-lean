/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.MassPath
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.ChartIntegral
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallFinal

/-!
# Rescaling of chart balls to the unit ball

For `τ > 0` we study the affine map `rescale c τ` from the unit ball to the ball of radius `τ`
around `c`, and its effect on `d dᶜ`, on Monge–Ampère lower bounds and on integrals.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

-- The affine map `z ↦ c + τ • z` of `ℂⁿ`. For `τ > 0` it sends the unit ball onto the ball of
-- radius `τ` around `c`.
def rescale (c : En n) (τ : ℝ) (z : En n) : En n := c + τ • z

-- The affine map `y ↦ τ⁻¹ • (y - c)` of `ℂⁿ`, the inverse of `rescale c τ` for `τ ≠ 0`.
def unscale (c : En n) (τ : ℝ) (y : En n) : En n := τ⁻¹ • (y - c)

theorem rescale_unscale {c : En n} {τ : ℝ} (hτ : 0 < τ) (y : En n) :
    rescale c τ (unscale c τ y) = y := by
  rw [rescale, unscale, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]; abel

theorem unscale_rescale {c : En n} {τ : ℝ} (hτ : 0 < τ) (z : En n) :
    unscale c τ (rescale c τ z) = z := by
  rw [rescale, unscale, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

theorem rescale_contDiff (c : En n) (τ : ℝ) : ContDiff ℝ ∞ (rescale c τ) :=
  contDiff_const.add (contDiff_id.const_smul τ)

theorem unscale_contDiff (c : En n) (τ : ℝ) : ContDiff ℝ ∞ (unscale c τ) :=
  (contDiff_id.sub contDiff_const).const_smul τ⁻¹

theorem rescale_mem {c : En n} {τ : ℝ} (hτ : 0 < τ) {s : ℝ} {z : En n} :
    rescale c τ z ∈ Metric.closedBall c (τ * s) ↔ ‖z‖ ≤ s := by
  rw [Metric.mem_closedBall, dist_eq_norm, rescale, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hτ.le, mul_le_mul_iff_right₀ hτ]

theorem norm_unscale {c : En n} {τ : ℝ} (hτ : 0 < τ) {s : ℝ} {y : En n} :
    ‖unscale c τ y‖ ≤ s ↔ y ∈ Metric.closedBall c (τ * s) := by
  rw [← rescale_mem hτ (c := c), rescale_unscale hτ]

theorem ddcEuclid_rescale {c : En n} {τ : ℝ} {h : En n → ℝ} {z : En n}
    (hh : ContDiffAt ℝ ∞ h (rescale c τ z)) :
    ddcEuclid (h ∘ rescale c τ) z = (τ ^ 2) • ddcEuclid h (rescale c τ z) := by
  let L : En n →L[ℂ] En n := (τ : ℂ) • ContinuousLinearMap.id ℂ (En n)
  have hL : ∀ v, L v = τ • v := fun v ↦ by
    ext i; simp [L]
  have hF : HasFDerivAt (𝕜 := ℂ) (rescale c τ) L z := by
    have h1 : rescale c τ = fun z ↦ c + L z := by funext z; rw [hL]; rfl
    rw [h1]; exact L.hasFDerivAt.const_add c
  have hFs : ContDiffAt ℂ ∞ (rescale c τ) z := by
    have h1 : rescale c τ = fun z ↦ c + L z := by funext z; rw [hL]; rfl
    rw [h1]; exact contDiffAt_const.add L.contDiff.contDiffAt
  rw [ddcEuclid_comp hFs hh, hF.fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e, pull_apply, hL, hL, ContinuousAlternatingMap.vecCons_smul, two_smul_right,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem mongeAmpereSet_scale {A : TwoForm n} {s c : ℝ} (hc : 0 < c) :
    (c • A, s + n * Real.log c) ∈ mongeAmpereSet n ↔ (A, s) ∈ mongeAmpereSet n := by
  have h1 : Real.exp (s + n * Real.log c) = c ^ n * Real.exp s := by
    rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity), mul_comm]
  have h2 : Psd (c • A) ↔ Psd A := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc.le⟩
    have := h.smul (inv_pos.mpr hc).le
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  constructor
  · rintro ⟨k1, k2⟩
    refine ⟨h2.mp k1, ?_⟩
    simp only at k2
    rw [h1, formDet_const_smul] at k2
    exact le_of_mul_le_mul_left k2 (by positivity)
  · rintro ⟨k1, k2⟩
    refine ⟨h2.mpr k1, ?_⟩
    simp only
    rw [h1, formDet_const_smul]
    exact mul_le_mul_of_nonneg_left k2 (by positivity)

theorem exists_scale (R : RealCoordinateMap n) (c : En n) {τ : ℝ} (hτ : 0 < τ) :
    ∃ J : ℝ, 0 < J ∧ ∀ f : En n → ℝ, ∫ y, f y ∂(chartMeasure R) = J * ∫ z, f (rescale c τ z) := by
  obtain ⟨k, hk0, hk1, hk⟩ : ∃ k : ENNReal, k ≠ 0 ∧ k ≠ ⊤ ∧ chartMeasure R =
    k • (volume : Measure (En n)) :=
    ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (chartMeasure R) volume).ne' |>
      fun h ↦ by
      exact_mod_cast h, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul (chartMeasure R)
        volume⟩
  set N := Module.finrank ℝ (En n) with hN
  refine ⟨k.toReal * τ ^ N, mul_pos (ENNReal.toReal_pos hk0 hk1) (by positivity), fun f ↦ ?_⟩
  have h1 : ∫ z, f (rescale c τ z) = (τ ^ N)⁻¹ * ∫ y, f y := by
    have h2 := Measure.integral_comp_smul (volume : Measure (En n)) (fun y ↦ f (c + y)) τ
    rw [integral_add_left_eq_self, abs_of_pos (by positivity), smul_eq_mul] at h2
    exact h2
  rw [hk, integral_smul_measure, h1, smul_eq_mul]
  field_simp

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
