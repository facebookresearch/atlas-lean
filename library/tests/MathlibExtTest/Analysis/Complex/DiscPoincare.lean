/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import MathlibExt.Analysis.Complex.DiscPoincare

/-!
# Tests for the Poincaré inequality in `L¹` on a disc
-/

open Set Filter Metric MeasureTheory

namespace MathlibExtTest.Analysis.Complex.DiscPoincare

-- A continuously differentiable function with vanishing derivative on a disc is constant there.
example {h : ℂ → ℝ} {c : ℂ} {r : ℝ} (hh : ContDiffOn ℝ 1 h (ball c r))
    (h0 : ∀ z ∈ ball c r, fderiv ℝ h z = 0) : ∃ a, ∀ z ∈ ball c r, h z = a := by
  obtain ⟨a, ha⟩ := Complex.exists_setLIntegral_eNorm_sub_le hh
  refine ⟨a, ?_⟩
  have h1 : ∫⁻ z in ball c r, ‖fderiv ℝ h z‖ₑ = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_ball fun z hz ↦ by
      simp only [h0 z hz, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero], lintegral_zero]
  have hc : ContinuousOn (fun z ↦ h z - a) (ball c r) := hh.continuousOn.sub continuousOn_const
  rw [h1, mul_zero, nonpos_iff_eq_zero,
    lintegral_eq_zero_iff' (hc.aestronglyMeasurable measurableSet_ball).eNorm] at ha
  have h2 : (fun z ↦ h z - a) =ᵐ[volume.restrict (ball c r)] fun _ ↦ 0 := by
    filter_upwards [ha] with z hz using by simpa using hz
  exact fun z hz ↦ sub_eq_zero.mp
    (Measure.eqOn_open_of_ae_eq h2 isOpen_ball hc continuousOn_const hz)

-- The radius may be nonpositive; the disc is then empty.
example (h : ℂ → ℝ) (c : ℂ) : ∃ a : ℝ, ∫⁻ z in ball c (-1), ‖h z - a‖ₑ ≤
    ENNReal.ofReal (8 * -1) * ∫⁻ z in ball c (-1), ‖fderiv ℝ h z‖ₑ :=
  Complex.exists_setLIntegral_eNorm_sub_le (by simp [ball_eq_empty.mpr, contDiffOn_empty])

end MathlibExtTest.Analysis.Complex.DiscPoincare
