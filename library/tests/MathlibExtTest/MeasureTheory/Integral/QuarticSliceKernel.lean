/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.QuarticSliceKernel

/-! # Tests for the quartic kernel and its slice integral -/

open Real Topology Filter Set MeasureTheory

namespace QuarticSliceKernelTest

example : quarticSliceKernel (0, 0) = 0 ∧ quarticSliceKernel (1, -1) = -1 := by
  norm_num [quarticSliceKernel]

example (I : BoxIntegral.Box (Fin 1)) :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ quarticSliceKernel (t 0, -1)) (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul :=
  (quarticSliceKernel_horizontal (-1)).2 I

-- Continuity along either zero section does not imply joint continuity there.
example : ContinuousAt (fun x : ℝ ↦ quarticSliceKernel (x, 0)) 0 ∧
    ContinuousAt (fun y : ℝ ↦ quarticSliceKernel (0, y)) 0 ∧ ¬ Continuous quarticSliceKernel :=
  ⟨(quarticSliceKernel_horizontal 0).1.continuousAt, (quarticSliceKernel_vertical 0).continuousAt,
    fun h ↦ not_continuousAt_quarticSliceKernel_origin h.continuousAt⟩

example : (∫ x in (0 : ℝ)..1, quarticSliceKernel (x, -1)) = -(π / 4) ∧
    (∫ x in (0 : ℝ)..1, quarticSliceKernel (x, 0)) = 0 := by
  simp [integral_quarticSliceKernel, arctan_one]

-- A two-sided limit cannot exist, regardless of which value is assigned at zero.
example : ¬ ∃ c : ℝ, Tendsto (fun y : ℝ ↦ ∫ x in (0 : ℝ)..1, quarticSliceKernel (x, y))
    (𝓝[≠] 0) (𝓝 c) := by
  rintro ⟨c, h⟩
  have hr := tendsto_nhds_unique integral_quarticSliceKernel_oneSidedLimits.1
    (h.mono_left (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht ↦ ht.ne')))
  have hl := tendsto_nhds_unique integral_quarticSliceKernel_oneSidedLimits.2
    (h.mono_left (nhdsWithin_mono _ (show Iio (0 : ℝ) ⊆ {0}ᶜ from fun _ ht ↦ ht.ne)))
  linarith [pi_pos]

example : ¬ Continuous (fun y : ℝ ↦ ∫ x in (0 : ℝ)..1, quarticSliceKernel (x, y)) :=
  fun h ↦ not_continuousAt_integral_quarticSliceKernel h.continuousAt

end QuarticSliceKernelTest
