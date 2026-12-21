/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.TrigonometricEndpoints

open Set Complex Real

-- The endpoint values of the corner function agree; differentiability is not required.
example {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (c : ℤ → ℂ), ∀ x ∈ Icc (-π) π,
    ‖Complex.ofReal |x| - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x)‖ < ε := by
  apply exists_trigonometric_approx_of_endpoints_eq (f := fun x : ℝ => Complex.ofReal |x|)
    (by fun_prop) (by simp) hε

private theorem ramp_gap : ‖(π : ℂ) - ((-π : ℝ) : ℂ)‖ / 2 = π := by
  rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [pi_pos])]
  ring

-- Strict tolerance at the threshold is impossible for the ramp, whose endpoints differ by 2π.
example : ¬ ∃ (N : ℕ) (c : ℤ → ℂ), ∀ x ∈ Icc (-π) π,
    ‖(x : ℂ) - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x)‖ < π := by
  intro h
  have ht := (exists_trigonometric_approx_iff_half_endpoint_gap_lt
    (f := fun x : ℝ => (x : ℂ)) continuous_ofReal.continuousOn π).mp h
  simp only [ramp_gap, lt_self_iff_false] at ht

-- Every strictly larger tolerance is feasible for the same ramp.
example {E : ℝ} (hE : π < E) : ∃ (N : ℕ) (c : ℤ → ℂ), ∀ x ∈ Icc (-π) π,
    ‖(x : ℂ) - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (I * k * x)‖ < E :=
  (exists_trigonometric_approx_iff_half_endpoint_gap_lt (f := fun x : ℝ => (x : ℂ))
    continuous_ofReal.continuousOn E).mpr (by simpa only [ramp_gap] using hE)
