/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.AngularWaveMultipliers
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Fourier.Inversion

/-!
# Gaussian summation at the origin
-/

open Filter MeasureTheory
open scoped BoundedContinuousFunction FourierTransform Real Topology

namespace AngularFourier

/-- Let $f : \mathbb R^n \to \mathbb C$ be bounded, continuous and integrable, and assume
its angular Fourier transform $\widehat f(\xi) = \int f(y)e^{-i y\cdot\xi}\,dy$ is integrable.
With Lebesgue measure, the integral of $\widehat f(\xi)$ weighted by
$(2\pi)^{-n} e^{-\lVert a\xi\rVert^2/4}$ tends to $f(0)$ as $a$ decreases to zero.
Without the Gaussian factor, $(2\pi)^{-n}\int \widehat f(\xi)\,d\xi$ equals $f(0)$.

Source: [J. Kinnunen, *Partial Differential Equations* (§3.2, p. 68; §3.5, Theorem 3.14
and proof, Steps 1–3, pp. 75–77) (not read; unverified)][kinnunen2025pde]. -/
public theorem gaussian_summation_at_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →ᵇ ℂ)
    (hf : Integrable f) (hF : Integrable (fourier f)) :
    Tendsto (fun a : ℝ ↦ ((2 * π) ^ n)⁻¹ •
      ∫ ξ, Real.exp (-(‖a • ξ‖ ^ 2) / 4) • fourier f ξ) (𝓝[>] 0) (𝓝 (f 0)) ∧
    f 0 = ((2 * π) ^ n)⁻¹ • ∫ ξ, fourier f ξ := by
  have hcyclic : Integrable (𝓕 ⇑f) :=
    (integrable_comp_smul_iff volume (𝓕 ⇑f) (by positivity : (2 * π)⁻¹ ≠ 0)).mp hF
  have hinv : f 0 = ((2 * π) ^ n)⁻¹ • ∫ ξ, fourier f ξ := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fourier f) (2 * π) (hR := by positivity)
    rw [finrank_euclideanSpace_fin] at h
    rw [← h, ← hf.fourierInv_fourier_eq hcyclic f.continuous.continuousAt]
    simp only [fourier, inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]
    simp [Real.fourierInv_eq]
  refine ⟨?_, hinv⟩
  rw [hinv]
  apply Tendsto.const_smul
  -- Mathlib uses the multiplier exp(-‖ξ‖²/c) with c tending to infinity.
  have ht : Tendsto (fun a : ℝ ↦ a ^ 2 / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).div_const 4
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      change 0 < a ^ 2 / 4
      positivity
  have hdamp := (Real.tendsto_integral_cexp_sq_smul hF).comp (tendsto_inv_nhdsGT_zero.comp ht)
  refine hdamp.congr' ?_
  filter_upwards with a
  simp only [Function.comp_apply, inv_inv]
  congr 1
  funext ξ
  rw [← Complex.coe_smul, Complex.ofReal_exp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  push_cast
  ring_nf

end AngularFourier
