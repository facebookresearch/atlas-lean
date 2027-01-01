/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalZeros
import Mathlib.Tactic.Positivity

/-! # Tests for the local zeros of zeta -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex Filter

-- One unit of vertical displacement is allowed, including the endpoint.
example {Z : Finset ℂ} {H v : ℝ} (h : LocalZeros v H Z)
    (hz : riemannZeta (1 / 2 + ((v + 1 : ℝ) : ℂ) * I) = 0) :
    1 / 2 + ((v + 1 : ℝ) : ℂ) * I ∈ Z := by
  apply h.mem_of_near hz <;> norm_num

-- At real part one, the simple fractions can only lower the upper bound.
example {Z : Finset ℂ} {H v : ℝ} (h : LocalZeros v H Z)
    (hz : riemannZeta (1 + v * I) ≠ 0) :
    -(logDeriv riemannZeta (1 + v * I)).re ≤ H := by
  have hb := h.signed (s := 1 + v * I) (by norm_num [Metric.mem_closedBall, dist_eq_norm]) hz
  refine hb.trans (sub_le_self _ (Finset.sum_nonneg fun a _ => ?_))
  norm_num
  positivity

-- Specialize the simultaneous estimate at the lower endpoint of the range of heights.
example (rh : RiemannHypothesis) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∃ Z, LocalZeros (T / 4) (C * Real.log T) Z := by
  obtain ⟨C, _, h⟩ := exists_localZeros rh
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 0] with T hT ht
  exact hT _ le_rfl (by linarith)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
