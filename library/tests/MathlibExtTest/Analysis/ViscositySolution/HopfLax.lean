/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ViscositySolution.HopfLax
import Mathlib.Analysis.Convex.Mul

open Filter Set Topology MathlibExt.Analysis.ViscositySolution
  MathlibExt.Analysis.ViscositySolutionWanted

namespace MathlibExtTest.Analysis.ViscositySolution

-- For a clipped distance the trace at x = 1 is 1, but plugging t = 0 directly into the
-- infimum gives 0. The viscosity equation only concerns the open half-space.
example :
    let g (x : ℝ) := min ‖x‖ 1
    let L (v : ℝ) := ⨆ p : ℝ →L[ℝ] ℝ, p v - ‖p‖ ^ 2
    let u (q : ℝ × ℝ) := ⨅ y : ℝ, q.2 * L (q.2⁻¹ • (q.1 - y)) + g y
    IsViscositySolution (fun _ _ p => p (0, 1) + ‖p.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)‖ ^ 2)
        (univ ×ˢ Ioi 0) u ∧
      Tendsto u (𝓝[univ ×ˢ Ioi 0] (1, 0)) (𝓝 1) ∧ u (1, 0) = 0 := by
  intro g L u
  have hs : Tendsto (fun p : ℝ →L[ℝ] ℝ => ‖p‖ ^ 2 / ‖p‖) (cocompact _) atTop := by
    refine tendsto_norm_cocompact_atTop.congr fun p => ?_
    by_cases h : ‖p‖ = 0 <;> simp [h, sq]
  have hg (x : ℝ) : 0 ≤ g x := le_min (norm_nonneg _) zero_le_one
  obtain ⟨hsol, hlim⟩ := hopfLax_isViscositySolution (fun p : ℝ →L[ℝ] ℝ => ‖p‖ ^ 2)
    ((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2) hs g
    ⟨1, lipschitzWith_one_norm.min_const 1⟩
    ⟨1, fun x => (abs_of_nonneg (hg x)).trans_le (min_le_right _ _)⟩
  refine ⟨hsol, ?_, ?_⟩
  · simpa [u, L, g] using hlim 1
  · simp only [u, zero_mul, zero_add]
    have hb : BddBelow (range g) := ⟨0, forall_mem_range.mpr hg⟩
    exact le_antisymm ((ciInf_le hb 0).trans (by simp [g])) (le_ciInf hg)

end MathlibExtTest.Analysis.ViscositySolution
