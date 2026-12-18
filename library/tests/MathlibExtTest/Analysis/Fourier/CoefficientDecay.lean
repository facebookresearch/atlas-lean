/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.CoefficientDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex MeasureTheory Set

-- `sin` is the periodic primitive of `cos`, so its coefficients decay like `1 / |n|`.
example : ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
    ‖fourierCoeffOn (neg_lt_self Real.pi_pos) (fun x ↦ (Real.sin x : ℂ)) n‖ ≤
      C / |(n : ℝ)| := by
  refine FourierCoefficientDecay.exists_norm_fourierCoeff_le (g := fun x ↦ (Real.cos x : ℂ))
    (fun x ↦ by simp [Real.sin_add_two_pi]) (fun a b ↦ by
      exact (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable a b)
    (fun a b ↦ ⟨1, fun x _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x⟩) fun x ↦ ?_
  rw [intervalIntegral.integral_ofReal, integral_cos]
  simp

-- A constant function, the primitive of `0`, also satisfies the bound.
example (z : ℂ) : ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
    ‖fourierCoeffOn (neg_lt_self Real.pi_pos) (fun _ ↦ z) n‖ ≤ C / |(n : ℝ)| :=
  FourierCoefficientDecay.exists_norm_fourierCoeff_le (f := fun _ ↦ z) (g := fun _ ↦ 0)
    (fun _ ↦ rfl) (fun _ _ ↦ intervalIntegrable_const) (fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    fun _ ↦ by simp

-- The hypotheses allow `g` that is not Riemann integrable: the indicator of the rationals is
-- bounded and integrable with zero integrals, so `f = 0` is its periodic primitive.
example : ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
    ‖fourierCoeffOn (neg_lt_self Real.pi_pos) (fun _ ↦ (0 : ℂ)) n‖ ≤ C / |(n : ℝ)| := by
  set g : ℝ → ℂ := (range ((↑) : ℚ → ℝ)).indicator 1 with hgdef
  have hg0 : g =ᵐ[volume] 0 := by
    have hnull : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
    exact Filter.eventuallyEq_of_mem (compl_mem_ae_iff.mpr hnull)
      fun x hx ↦ indicator_of_notMem hx _
  refine FourierCoefficientDecay.exists_norm_fourierCoeff_le (g := g) (fun _ ↦ rfl)
    (fun a b ↦ (intervalIntegrable_const (c := (0 : ℂ))).congr_ae
      (ae_restrict_of_ae hg0.symm))
    (fun _ _ ↦ ⟨1, fun x _ ↦ by
      by_cases hx : x ∈ range ((↑) : ℚ → ℝ) <;> simp [hgdef, hx]⟩) fun x ↦ ?_
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (hg0.mono fun t ht _ ↦ ht)]
  simp
