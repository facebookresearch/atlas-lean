/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionalAnalysis.VolterraBall

open Set Metric ContinuousMap
open scoped BoundedContinuousFunction

local notation "D" => Set.Icc (0 : ℝ) 1

-- At the left endpoint every primitive vanishes.
example (f : D →ᵇ ℂ) : complexVolterra f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  rw [complexVolterra_apply]; simp

-- An imaginary constant tests integration in the complex, not just the real, codomain.
example : complexVolterra (BoundedContinuousFunction.const D Complex.I)
    ⟨1, zero_le_one, le_rfl⟩ = Complex.I := by
  rw [complexVolterra_apply]
  simp [BoundedContinuousFunction.const_apply, intervalIntegral.integral_const]

-- For inputs in the unit ball the primitives are nonexpanding.
example (f : D →ᵇ ℂ) (hf : ‖f‖ ≤ 1) (x y : D) :
    dist (complexVolterra f x) (complexVolterra f y) ≤ dist x y :=
  (dist_complexVolterra_le f x y).trans (mul_le_of_le_one_left dist_nonneg hf)

example : IsCompactOperator complexVolterra ∧ IsCompact (closure (complexVolterra '' ball 0 1)) :=
  ⟨complexVolterra_compact_not_closed_ball.1, complexVolterra_compact_not_closed_ball.2.1⟩

-- Compact closure does not make the closed unit ball image itself compact.
example : ¬ IsCompact (complexVolterra '' closedBall 0 1) :=
  fun h => complexVolterra_compact_not_closed_ball.2.2 h.isClosed
