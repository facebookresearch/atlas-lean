/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.MeanValueFailures

open Set

-- No point of the open unit interval satisfies the mean value identity.
example : ∃ f : ℝ → ℂ, Differentiable ℝ f ∧
    ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1, f 1 - f 0 = deriv f ξ * ((1 : ℝ) - 0 : ℝ) := by
  obtain ⟨f, hf, h0, h1, hd⟩ := Real.exists_differentiable_eq_zero_eq_zero_deriv_ne_zero
  refine ⟨f, hf, fun ⟨ξ, hξ, h⟩ ↦ hd ξ (Ioo_subset_Icc_self hξ) ?_⟩
  rw [h0, h1, sub_zero] at h
  simpa using h.symm

-- No point of the unit interval carries the average value of the integrand.
example : ∃ f : ℝ → ℂ, Continuous f ∧ ¬ ∃ c ∈ Icc (0 : ℝ) 1, f c = ∫ t in (0 : ℝ)..1, f t := by
  obtain ⟨f, hf, hi, hne⟩ := Real.exists_continuous_integral_eq_zero_ne_zero
  exact ⟨f, hf, fun ⟨c, hc, h⟩ ↦ hne c hc (h.trans hi)⟩
