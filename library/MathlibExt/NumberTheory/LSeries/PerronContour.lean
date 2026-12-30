/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectangleIntegralExponentialPole
public import MathlibExt.Analysis.Fourier.FiniteMeanSquare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite vertical integrals on a Perron rectangle

The inverse Fourier transform uses frequency `t` and height `2πt`. This convention puts
the normalizing factor `1/(2π)` in the change of variables rather than in Plancherel.
-/

open Complex Set MeasureTheory RectilinearRectangle Polynomial
open scoped FourierTransform

namespace MetaMathlibExt.Perron

/-- Values of `F` on the line of real part `σ`, parametrized by frequency and cut off
at `|t| ≤ M`. -/
@[expose] public noncomputable def band (F : ℂ → ℂ) (σ M : ℝ) : ℝ → ℂ :=
  (Icc (-M) M).indicator (fun t => F (σ + (2 * Real.pi * t : ℝ) * I))

private lemma vertical (F : ℂ → ℂ) (σ v : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (Real.exp (σ * v) : ℂ) * 𝓕⁻ (band F σ M) v =
      ((∫ t : ℝ in -(2 * Real.pi * M)..2 * Real.pi * M,
        F (σ + t * I) * exp ((σ + t * I) * v)) / (2 * Real.pi : ℂ)) := by
  let p := 2 * Real.pi
  have hp : 0 < p := by unfold p; positivity
  let f (t : ℝ) := F (σ + t * I) * exp ((σ + t * I) * v)
  have hs := intervalIntegral.integral_comp_mul_left (a := -M) (b := M) f hp.ne'
  rw [mul_neg, intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    ← integral_Icc_eq_integral_Ioc, Complex.real_smul, ofReal_inv, mul_comm, ← div_eq_mul_inv] at hs
  change _ = (∫ t : ℝ in -(p * M)..p * M, f t) / (2 * Real.pi : ℂ)
  rw [show (2 * Real.pi : ℂ) = (p : ℂ) by dsimp [p]; push_cast; rfl, ← hs,
    Real.fourierInv_eq', ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  by_cases ht : t ∈ Icc (-M) M
  · simp only [band, indicator_of_mem ht, Real.inner_apply, smul_eq_mul, f, p, ofReal_exp]
    rw [← mul_assoc, ← exp_add, mul_comm (F _)]
    congr 2
    push_cast
    ring
  · simp [band, ht]

private lemma symmetric_log {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in Icc (-M) M, (1 + |t|)⁻¹) = 2 * Real.log (1 + M) := by
  have hi : Continuous fun t : ℝ => (1 + |t|)⁻¹ := by fun_prop (disch := intros; positivity)
  have hs : (∫ t in (0 : ℝ)..M, (1 + |t|)⁻¹) = Real.log (1 + M) := by
    rw [intervalIntegral.integral_congr (g := fun t => (1 + t)⁻¹) (by
      intro t ht
      rw [uIcc_of_le hM] at ht
      simp [abs_of_nonneg ht.1]), intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹),
      integral_inv_of_pos (by norm_num) (by positivity)]
    simp
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := M)
    (fun t : ℝ => (1 + |t|)⁻¹)
  simp only [abs_neg, neg_zero] at hn
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (-M) 0)
      (hi.intervalIntegrable 0 M), ← hn, hs, two_mul]

/-- Let `M ≥ 0`. If `F` is continuous on a vertical line and its squared norm at height `2πt` is
at most `A / (1 + |t|)` on `[-M,M]`, then the inverse transform of the cut-off line belongs to `L²`
and its integrated squared norm is at most `2A log(1+M)`. -/
public theorem integral_norm_fourierInv_band_sq_le {F : ℂ → ℂ} {σ M A : ℝ} (hM : 0 ≤ M)
    (hc : Continuous fun t : ℝ => F (σ + (2 * Real.pi * t : ℝ) * I))
    (hb : ∀ t : ℝ, |t| ≤ M → ‖F (σ + (2 * Real.pi * t : ℝ) * I)‖ ^ 2 ≤ A / (1 + |t|)) :
    MemLp (𝓕⁻ (band F σ M)) 2 ∧ (∫ v, ‖𝓕⁻ (band F σ M) v‖ ^ 2) ≤
      2 * A * Real.log (1 + M) := by
  let f (t : ℝ) := F (σ + (2 * Real.pi * t : ℝ) * I)
  have hi : Integrable (band F σ M) :=
    hc.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have he (t : ℝ) : ‖band F σ M t‖ ^ 2 =
      (Icc (-M) M).indicator (fun t => ‖f t‖ ^ 2) t := by
    by_cases ht : t ∈ Icc (-M) M <;> simp [band, f, ht]
  have hm : MemLp (band F σ M) 2 := by
    apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
    simp_rw [he]
    exact (hc.norm.pow 2).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  obtain ⟨h₂, heq⟩ := Real.fourierInv_plancherel hi hm
  refine ⟨h₂, heq.trans_le ?_⟩
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ t in Icc (-M) M, A * (1 + |t|)⁻¹ := by
      apply setIntegral_mono_on (hc.norm.pow 2).continuousOn.integrableOn_Icc
        (ContinuousOn.integrableOn_Icc (by fun_prop (disch := intros; positivity)))
        measurableSet_Icc
      intro t ht
      exact (hb t (abs_le.mpr ht)).trans_eq (div_eq_mul_inv _ _)
    _ = _ := by rw [integral_const_mul, symmetric_log hM]; ring

private lemma horizontal {b c v M D y : ℝ} {F : ℂ → ℂ} (hbc : b ≤ c)
    (hv : 0 ≤ v) (hM : 1 ≤ M) (hy : M ≤ |y|) (hD : 0 ≤ D)
    (hh : ∀ s : ℂ, s.re ∈ Icc b c → 1 ≤ |s.im| → ‖F s‖ ≤ D / |s.im| ^ (1 / 4 : ℝ)) :
    ‖∫ x : ℝ in b..c, F (x + y * I) * exp ((x + y * I) * v)‖ ≤
      D / M ^ (1 / 4 : ℝ) * Real.exp (c * v) * |c - b| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hbc] at hx
  have h := hh (x + y * I) (by simpa using And.intro hx.1.le hx.2)
    (by simpa using hM.trans hy)
  simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at h
  rw [norm_mul, norm_exp, mul_re]
  simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, add_re, mul_I_re, neg_zero, add_zero]
  have hM₀ : 0 < M := by linarith
  exact mul_le_mul (h.trans (by gcongr)) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hx.2 hv)) (Real.exp_pos _).le (by positivity)

/-- Let `b < 1 < c` and suppose `F(s) = G(s)/(s-1)^d` away from `1`, where `G` is
holomorphic throughout the closed strip from `b` to `c`. Assume `‖F(s)‖ ≤ D/|Im s|^(1/4)`
on the strip at heights of absolute value at least one, with `D ≥ 0`. There is one real
polynomial giving the main term for every nonnegative log argument `v` and cutoff `M ≥ 1`.
The error for the real part of the right integral is bounded by the left integral and a
horizontal error of order `exp(cv)/M^(1/4)`. -/
public theorem exists_polynomial_band_error {b c D : ℝ} {F G : ℂ → ℂ} {d : ℕ}
    (hb : b < 1) (hc : 1 < c) (hD : 0 ≤ D)
    (hg : ∀ s : ℂ, s.re ∈ Icc b c → DifferentiableAt ℂ G s)
    (he : ∀ s : ℂ, s ≠ 1 → F s = G s / (s - 1) ^ d)
    (hh : ∀ s : ℂ, s.re ∈ Icc b c → 1 ≤ |s.im| → ‖F s‖ ≤ D / |s.im| ^ (1 / 4 : ℝ)) :
    ∃ P : ℝ[X], ∀ M v : ℝ, 1 ≤ M → 0 ≤ v →
      |Real.exp (c * v) * (𝓕⁻ (band F c M) v).re - Real.exp v * P.eval v| ≤
        Real.exp (b * v) * ‖𝓕⁻ (band F b M) v‖ +
          2 * D * |c - b| * Real.exp (c * v) / M ^ (1 / 4 : ℝ) := by
  obtain ⟨P, hP⟩ := exists_polynomial_boundaryIntegral_exp hb hc hg he
  refine ⟨P, fun M v hM hv => ?_⟩
  let Y := 2 * Real.pi * M
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hM₀ := zero_le_one.trans hM
  have hY : M ≤ Y := le_mul_of_one_le_left hM₀ hπ
  let f (s : ℂ) := F s * exp (s * v)
  let H (y : ℝ) := ∫ x : ℝ in b..c, f (x + y * I)
  let W := (H (-Y) - H Y) / (2 * Real.pi * I : ℂ)
  let V (x : ℝ) := (Real.exp (x * v) : ℂ) * 𝓕⁻ (band F x M) v
  have hid : (ofBounds b c (-Y) Y).boundaryIntegral f / (2 * Real.pi * I : ℂ) =
      W + V c - V b := by
    dsimp only [W, V, H, f, Y]
    rw [vertical F c v hM₀, vertical F b v hM₀]
    simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
      ofBounds_second_re, ofBounds_second_im, smul_eq_mul]
    have hπ₀ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have halg (a₀ a₁ r l : ℂ) :
        (a₀ - a₁ + I * r - I * l) / (2 * Real.pi * I : ℂ) =
          (a₀ - a₁) / (2 * Real.pi * I : ℂ) + r / (2 * Real.pi : ℂ) - l / (2 * Real.pi : ℂ) := by
      field_simp [I_ne_zero]
    exact halg _ _ _ _
  have hw : ‖W‖ ≤ 2 * D * |c - b| * Real.exp (c * v) / M ^ (1 / 4 : ℝ) := by
    have hu (y : ℝ) (hy : M ≤ |y|) : ‖H y‖ ≤
        D / M ^ (1 / 4 : ℝ) * Real.exp (c * v) * |c - b| :=
      horizontal (hb.trans hc).le hv hM hy hD hh
    have h1 : 1 ≤ ‖(2 * Real.pi * I : ℂ)‖ := by simpa [norm_mul, abs_of_pos Real.pi_pos] using hπ
    unfold W
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) h1).trans ?_
    have hy : M ≤ |Y| := hY.trans (le_abs_self _)
    refine (norm_sub_le _ _).trans ((add_le_add (hu (-Y) (by rwa [abs_neg])) (hu Y hy)).trans_eq ?_)
    ring
  have hmain : (W + V c - V b).re = Real.exp v * P.eval v := by
    rw [← hid]
    exact hP v Y (hM.trans hY)
  rw [← hmain, ← re_ofReal_mul]
  change |(V c).re - (W + V c - V b).re| ≤ _
  rw [← sub_re, show V c - (W + V c - V b) = V b - W by ring]
  refine (abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ hw))
  dsimp only [V]
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]

end MetaMathlibExt.Perron
