/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Transfer

open MetaMathlibExt.ZetaTwelfthMoment Complex

-- The dyadic estimate also bounds a truncated interval at the right endpoint.
example : ∃ C T₀ : ℝ, ∀ T U : ℝ, T₀ ≤ T → T ≤ U → U ≤ 2 * T →
    (∫ t in T..U, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12) ≤ C * T ^ 2 * Real.log T ^ 16 := by
  obtain ⟨C, T₀, _, h⟩ := critical_dyadic
  refine ⟨C, T₀, fun T U hT hU hU' ↦ ?_⟩
  exact (intervalIntegral.integral_mono_interval le_rfl hU hU'
    (Filter.Eventually.of_forall fun x ↦ by positivity)
    (continuous_critical.intervalIntegrable _ _)).trans (h T hT)
