/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Unit-modulus random variables with mean one

A complex random variable `f` on a probability space with `|f| = 1` almost everywhere and
`∫ f = 1` equals `1` almost everywhere (the equality case of `|∫ f| ≤ ∫ |f|`).

## Main results

* `MeasureTheory.ae_eq_one_of_norm_eq_one_of_integral_eq_one`
-/

@[expose] public section

open MeasureTheory Complex Filter

namespace MeasureTheory

/-- If `‖f‖ = 1` almost everywhere and `∫ f ∂μ = 1` for a probability measure `μ`, then
`f = 1` almost everywhere. -/
theorem ae_eq_one_of_norm_eq_one_of_integral_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_norm : ∀ᵐ ω ∂μ, ‖f ω‖ = 1)
    (hf_int : ∫ ω, f ω ∂μ = 1) :
    ∀ᵐ ω ∂μ, f ω = 1 := by
  have hf_integrable : Integrable f μ := by
    refine ⟨hf_meas, ?_⟩
    simp only [HasFiniteIntegral, eNorm_eq_nnNorm]
    calc ∫⁻ ω, ↑‖f ω‖₊ ∂μ = ∫⁻ _, 1 ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hf_norm] with ω hω
          have : ‖f ω‖₊ = 1 := NNReal.coe_eq_one.mp hω
          simp [this]
        _ < ⊤ := by simp
  have hre_integrable : Integrable (fun ω => (f ω).re) μ :=
    hf_integrable.re
  have hint_re : ∫ ω, (f ω).re ∂μ = 1 := by
    have h := integral_re hf_integrable
    simp only [RCLike.re_to_complex] at h
    have h2 : (∫ x, f x ∂μ).re = 1 := by
      exact congr_arg Complex.re hf_int |>.trans Complex.one_re
    exact h.trans h2
  have hre_le : ∀ᵐ ω ∂μ, (f ω).re ≤ 1 := by
    filter_upwards [hf_norm] with ω hω
    exact (Complex.re_le_norm (f ω)).trans (le_of_eq hω)
  have hint_zero : ∫ ω, (1 - (f ω).re) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hre_integrable]
    simp [hint_re]
  have hge : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ 1 - (f ω).re := by
    filter_upwards [hre_le] with ω hω
    linarith
  have hre_eq : ∀ᵐ ω ∂μ, 1 - (f ω).re = 0 := by
    exact (integral_eq_zero_iff_of_nonneg_ae hge
      ((integrable_const _).sub hre_integrable)).mp hint_zero
  filter_upwards [hf_norm, hre_eq] with ω hω_norm hω_re
  have hre : (f ω).re = 1 := by linarith
  have him : (f ω).im = 0 := by
    have h2 : ‖f ω‖ ^ 2 = (f ω).re ^ 2 + (f ω).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    rw [hω_norm, hre] at h2
    nlinarith
  exact Complex.ext hre him

end MeasureTheory
