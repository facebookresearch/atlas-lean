/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ReciprocalInfiniteLimits

/-!
# Tests for infinite limits at a finite point by reciprocation

A limit along `cobounded ℂ` from `𝓝[≠] a` is the page's `ε`-form: `|f z| > M` for all `z ≠ a`
close enough to `a`. The equivalence turns the limit `1 / (z - a) → ∞` at `a` into the limit
`z - a → 0` on the sphere. A zero value has reciprocal `∞`, so the constant function `0` does
not tend to infinity: its reciprocal is constantly `∞`, which is not near `↑0`.
-/

open Filter Topology Bornology Metric

namespace ReciprocalInfiniteLimitsTests

/-- A limit along `cobounded ℂ` from `𝓝[≠] a` is the page's `ε`-form of an infinite limit. -/
example (a : ℂ) (f : ℂ → ℂ) :
    Tendsto f (𝓝[≠] a) (cobounded ℂ) ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ z : ℂ, z ≠ a → ‖z - a‖ < δ → M < ‖f z‖ := by
  rw [(nhdsWithin_hasBasis nhds_basis_ball _).tendsto_iff
    (hasBasis_cobounded_compl_closedBall (0 : ℂ))]
  simp only [true_imp_iff, Set.mem_inter_iff, mem_ball, Set.mem_compl_iff,
    Set.mem_singleton_iff, mem_closedBall, not_le, dist_eq_norm, sub_zero, gt_iff_lt]
  exact forall_congr' fun M => exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h z hz hza => h z ⟨hza, hz⟩, fun h z hz => h z hz.2 hz.1⟩

/-- The reciprocal `z - a` of `1 / (z - a)` tends to `↑0` on the sphere, so
`1 / (z - a) → ∞` at `a`. -/
example (a : ℂ) : Tendsto (fun z : ℂ => (z - a)⁻¹) (𝓝[≠] a) (cobounded ℂ) := by
  rw [Complex.tendsto_cobounded_iff_tendsto_riemannSphere_inv_nhds_zero]
  have h : Tendsto (fun z : ℂ => ((z - a : ℂ) : OnePoint ℂ)) (𝓝[≠] a)
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have hc : Tendsto (fun z : ℂ => z - a) (𝓝 a) (𝓝 (a - a)) := tendsto_id.sub_const a
    rw [sub_self] at hc
    exact (OnePoint.continuous_coe.tendsto 0).comp (hc.mono_left nhdsWithin_le_nhds)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  simp [RiemannSphere.inv_coe, OnePoint.invCoe, hza]

/-- The page's convention `1 / 0 = ∞`: the sphere reciprocal of the value `0` is `∞`. -/
example : RiemannSphere.inv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  rw [RiemannSphere.inv_coe, OnePoint.invCoe_zero]

/-- The constant function `0` does not tend to infinity: its reciprocal is constantly `∞`, and
`∞` lies in no neighbourhood of `↑0` small enough. -/
example (a : ℂ) : ¬ Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] a) (cobounded ℂ) := by
  rw [Complex.tendsto_cobounded_iff_tendsto_riemannSphere_inv_nhds_zero, RiemannSphere.inv_coe,
    OnePoint.invCoe_zero, tendsto_const_nhds_iff]
  exact OnePoint.infty_ne_coe 0

end ReciprocalInfiniteLimitsTests
