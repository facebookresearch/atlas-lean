/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Wrapping

import MathlibExt.Topology.Manifold.SphereSimplicity.NearLift

/-! # Two wrapped coordinates and one free coordinate -/

open MathlibExt.Topology.Manifold.SphereSimplicity Filter Topology

private abbrev Space := (Fin 2 → ℝ) × ℝ

example (h : ℝ → Space ≃ₜ Space) (h₀ : h 0 = 1)
    (hc : Continuous (fun z : ℝ × Space => h z.1 z.2))
    (hi : Continuous (fun z : ℝ × Space => (h z.1).symm z.2)) :
    ∃ q : Space → Space, IsLocalHomeomorph q ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ e : Space ≃ₜ Space, q (e 0) = h t (q 0) := by
  obtain ⟨q, K, hq, hk, move⟩ := wrapping 2
  refine ⟨q, hq, ?_⟩
  filter_upwards [lift_collar hq hk move 0 h h₀ hc hi (show (0 : ℝ) < 1 by grind)]
    with t ⟨e, _, he⟩
  exact ⟨e, (he 0 (by change |(0 : ℝ)| ≤ 1 / 10; grind)).2⟩
