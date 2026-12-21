/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.LogBesselCompanion

/-! # Tests for the normalized logarithmic Bessel companion -/

open MathlibExt.Analysis.SpecialFunctions

namespace MathlibExtTest.Analysis.SpecialFunctions.LogBesselCompanion

-- The notion only depends on the values of `u` near the puncture: a function that agrees with a
-- companion on a punctured slit disc around `0` is a companion too.
example (n : ℕ) (u v : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (huv : ∀ z ∈ Metric.ball (0 : ℂ) ρ, z ≠ 0 → z ∈ Complex.slitPlane → u z = v z)
    (hu : IsNormalizedLogBesselCompanion n u) : IsNormalizedLogBesselCompanion n v := by
  obtain ⟨r, b, c, hr, hb0, hsum, h⟩ := hu
  refine ⟨min r ρ, b, c, lt_min hr hρ, hb0,
    fun z hz ↦ hsum z (Metric.ball_subset_ball (min_le_left r ρ) hz), fun z hz hz0 hzs ↦ ?_⟩
  obtain ⟨hform, hode⟩ := h z (Metric.ball_subset_ball (min_le_left r ρ) hz) hz0 hzs
  -- On the open punctured slit disc of radius `ρ`, `u` and `v` agree, hence so do their
  -- derivatives at `z`.
  have hopen : IsOpen (Metric.ball (0 : ℂ) ρ ∩ ({0}ᶜ ∩ Complex.slitPlane)) :=
    Metric.isOpen_ball.inter (isOpen_compl_singleton.inter Complex.isOpen_slitPlane)
  have hev : u =ᶠ[nhds z] v := by
    filter_upwards [hopen.mem_nhds ⟨Metric.ball_subset_ball (min_le_right r ρ) hz, hz0, hzs⟩]
      with w hw
    exact huv w hw.1 hw.2.1 hw.2.2
  have h0 : u z = v z := hev.eq_of_nhds
  have h1 : deriv u z = deriv v z := hev.deriv_eq
  have h2 : deriv (deriv u) z = deriv (deriv v) z := hev.deriv.deriv_eq
  exact ⟨h0 ▸ hform, by rw [← h0, ← h1, ← h2]; exact hode⟩

end MathlibExtTest.Analysis.SpecialFunctions.LogBesselCompanion
