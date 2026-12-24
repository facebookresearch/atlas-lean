/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CoarserCompleteness.BoundedQuotients

/-! A single annihilating integer suffices for the finite covers at every scale. -/

open CoarserCompleteness Set Topology
open scoped Pointwise

example {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G]
    (n : ℕ) (hn : 0 < n) (he : ∀ x : G, n • x = 0) (h : ¬ TotallyBounded (univ : Set G)) :
    ∃ H : AddSubgroup G, IsClosed (H : Set G) ∧
      ∃ W : AddSubgroup H, IsOpen (W : Set H) ∧ Countable (H ⧸ W) ∧ Infinite (H ⧸ W) := by
  obtain ⟨H, hc, hw, _⟩ := closed_subgroup_with_core (G := G) (by
    intro U hu
    refine ⟨n, hn, {0}, finite_singleton _, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [natCast_zsmul, he]
    exact subset_add_left _ (mem_of_mem_nhds hu) rfl) h
  exact ⟨H, hc, hw⟩
