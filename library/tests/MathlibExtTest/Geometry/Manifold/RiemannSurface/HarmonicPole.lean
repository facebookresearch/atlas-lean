/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.RiemannSurface.HarmonicPole

/-!
# Tests for harmonic functions with a simple pole on a compact Riemann surface
-/

open Set Filter Topology InnerProductSpace
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.HarmonicPole

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
  [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]

-- With the singular part `Re (1 / z)` the function is harmonic away from `p`, but not bounded
-- above. In particular it is not constant, unlike a function harmonic on all of `X`.
example (p : X) : ∃ u : X → ℝ,
    (∀ x, x ≠ p → HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) ∧ ∀ M, ∃ x, M < u x := by
  obtain ⟨u, hu, h, hh, hp⟩ := RiemannSurface.exists_harmonicAt_eventually_eq_re_div_add p 1
  refine ⟨u, hu, fun M ↦ ?_⟩
  set z₀ := chartAt ℂ p p
  -- approach the pole along the points `z₀ + t` with `t > 0`
  have ht : Tendsto (fun t : ℝ ↦ z₀ + t) (𝓝[>] 0) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ ↦ z₀ + t := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simpa using ht.ne'
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, h z₀ - 1 < h (z₀ + t) :=
    (hh.1.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).eventually
      (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, M - (h z₀ - 1) < t⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop _)
  obtain ⟨t, h₀, h₁, h₂⟩ := ((ht.eventually hp).and (h₁.and h₂)).exists
  refine ⟨(chartAt ℂ p).symm (z₀ + t), ?_⟩
  have h₃ : (1 / (z₀ + t - z₀)).re = t⁻¹ := by
    rw [add_sub_cancel_left, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [h₀, h₃]
  linarith

end MathlibExtTest.Geometry.Manifold.RiemannSurface.HarmonicPole
