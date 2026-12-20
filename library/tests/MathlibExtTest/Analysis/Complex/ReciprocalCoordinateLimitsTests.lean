/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ReciprocalCoordinateLimits

/-!
# Tests for finite limits at infinity in the reciprocal coordinate

The filter `Bornology.cobounded ℂ` is the page's "all sufficiently large `|z|`": a limit along
it is the `ε`-form `|f z - b| < ε` for `|z|` beyond some radius. The equivalence then turns the
limit `1 + 1 / z → 1` at infinity into the limit `1 + u → 1` at zero, and the limit `1 / z → 0`
at infinity into `u → 0`.
-/

open Filter Topology Bornology Metric

namespace ReciprocalCoordinateLimitsTests

/-- A limit along `cobounded ℂ` is the page's `ε`-form of a limit at infinity. -/
example (f : ℂ → ℂ) (b : ℂ) :
    Tendsto f (cobounded ℂ) (𝓝 b) ↔ ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖f z - b‖ < ε := by
  rw [(hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_iff nhds_basis_ball]
  simp only [true_and, Set.mem_compl_iff, mem_closedBall, not_le, mem_ball, dist_eq_norm,
    sub_zero, gt_iff_lt]

/-- The right-hand side gives the limit `1 + 1 / z → 1` at infinity. -/
example : Tendsto (fun z : ℂ => 1 + z⁻¹) (cobounded ℂ) (𝓝 1) := by
  rw [Complex.tendsto_cobounded_iff_tendsto_comp_inv_nhdsNE_zero]
  simp only [inv_inv]
  have h : Tendsto (fun u : ℂ => 1 + u) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The left-hand side, for the limit `1 / z → 0` at infinity, gives `u → 0` through nonzero
values. -/
example : Tendsto (fun u : ℂ => u) (𝓝[≠] 0) (𝓝 0) := by
  have h := (Complex.tendsto_cobounded_iff_tendsto_comp_inv_nhdsNE_zero (fun z => z⁻¹) 0).mp
    tendsto_inv₀_cobounded
  simpa only [inv_inv] using h

end ReciprocalCoordinateLimitsTests
