/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90.Scales

open Filter Topology LieAlgebra LieGroup.IdentityChart
open scoped Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ⊤ G]
  [FiniteDimensional ℝ E] [ConnectedSpace G]

-- Both generators can be chosen in any prescribed neighborhood of the identity.
example {u v : GroupLieAlgebra 𝓘(ℝ, E) G}
    (h : Submodule.span ℝ (Set.range (adBracketFamily u v)) = ⊤)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ a ∈ U, ∃ b ∈ U, Dense (Subgroup.closure {a, b} : Set G) := by
  have hm (x : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, point G (t • x) ∈ U := by
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      have h₀ : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h₀.smul_const x
    exact ht ((tendsto_point E G) hU)
  obtain ⟨t, hd, hu, hv⟩ := ((eventually_dense_of_span h).and
    ((hm (tangentCoord E G u)).and (hm (tangentCoord E G v)))).exists
  exact ⟨_, hu, _, hv, hd⟩
