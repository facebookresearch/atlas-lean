/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.SphereNet

open Metric MathlibExt.Geometry.Convex

namespace MathlibExtTest.Geometry.Convex.SphereNet

/-- On the unit circle at scale `1/2`, the bound gives a net of at most `64` points. -/
example : ∃ N : Finset (EuclideanSpace ℝ (Fin 2)), (∀ ψ ∈ N, ‖ψ‖ = 1) ∧ N.card ≤ 64 ∧
    ∀ θ : EuclideanSpace ℝ (Fin 2), ‖θ‖ = 1 → ∃ ψ ∈ N, ‖θ - ψ‖ ≤ 1 / 2 := by
  obtain ⟨N, hN, hcard, hnet⟩ :=
    exists_finset_sphere_net 2 (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨N, fun ψ hψ => mem_sphere_zero_iff_norm.mp (hN hψ), ?_,
    fun θ hθ => hnet θ (mem_sphere_zero_iff_norm.mpr hθ)⟩
  norm_num at hcard
  exact_mod_cast hcard

/-- In dimension zero the unit sphere is empty, so the net is empty. -/
example {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin 0)), N = ∅ ∧ (N.card : ℝ) ≤ (4 / δ) ^ 0 := by
  obtain ⟨N, hN, hcard, -⟩ := exists_finset_sphere_net 0 hδ0 hδ1
  refine ⟨N, Finset.eq_empty_of_forall_notMem fun ψ hψ => ?_, hcard⟩
  have h := mem_sphere_zero_iff_norm.mp (hN hψ)
  rw [Subsingleton.elim ψ 0, norm_zero] at h
  exact zero_ne_one h

end MathlibExtTest.Geometry.Convex.SphereNet
