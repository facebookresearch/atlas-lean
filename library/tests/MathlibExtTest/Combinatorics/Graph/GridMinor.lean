/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.GridMinor

/-! # Tests for the grid theorem -/

open MetaMathlibExt SimpleGraph

-- Complete graphs have unbounded tree-width, so every grid is a minor of one of them.
example (r : ℕ) :
    ∃ n, IsMinor ⟨Fin r × Fin r, pathGraph r □ pathGraph r⟩ (cliqueFinGraph n) := by
  obtain ⟨k, hk⟩ := exists_grid_minor_of_not_hasTreewidthAtMost r
  refine ⟨k + 2, hk _ fun h ↦ ?_⟩
  have hK : (⊤ : SimpleGraph (Fin (k + 2))).HasTreewidthAtMost k := h
  simpa using hasTreewidthAtMost_top_iff.mp hK

-- Finite graphs that exclude a fixed grid as a minor have bounded tree-width.
example (𝒢 : Set FinGraph.{0}) (r : ℕ)
    (h : ∀ G ∈ 𝒢, ¬IsMinor ⟨Fin r × Fin r, pathGraph r □ pathGraph r⟩ G) :
    ∃ k, ∀ G ∈ 𝒢, G.G.HasTreewidthAtMost k := by
  obtain ⟨k, hk⟩ := exists_grid_minor_of_not_hasTreewidthAtMost r
  exact ⟨k, fun G hG ↦ by_contra fun hw ↦ h G hG (hk G hw)⟩
