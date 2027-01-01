/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexCoverBranching
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph

-- Deleting the center of the star leaves an empty cover at budget zero.
example : ∃ C, (starGraph (0 : Fin 3)).IsVertexCover C ∧ C.ncard ≤ 1 := by
  have h : (starGraph (0 : Fin 3)).Adj 0 1 := by decide
  apply (vertexCover_branch_on_edge h (le_refl 1)).1.mpr
  exact Or.inl ⟨∅, by unfold IsVertexCover; decide, by simp⟩

-- The forward implication applies to the singleton cover at the center.
example :
    (∃ D, ((starGraph (0 : Fin 3)).induce {x | x ≠ 0}).IsVertexCover D ∧ D.ncard ≤ 0) ∨
    (∃ D, ((starGraph (0 : Fin 3)).induce {x | x ≠ 1}).IsVertexCover D ∧ D.ncard ≤ 0) := by
  have h : (starGraph (0 : Fin 3)).Adj 0 1 := by decide
  exact (vertexCover_branch_on_edge h (le_refl 1)).1.mp
    ⟨{0}, by unfold IsVertexCover; decide, by simp⟩

-- Lifting the empty cover adds the center.
example : (starGraph (0 : Fin 3)).IsVertexCover {0} := by
  have h : (starGraph (0 : Fin 3)).Adj 0 1 := by decide
  simpa using ((vertexCover_branch_on_edge h (le_refl 1)).2.1 ∅ (by
    unfold IsVertexCover
    decide)).1

-- At the other endpoint, lift a singleton even though it exceeds the reduced budget of zero.
example : (starGraph (0 : Fin 3)).IsVertexCover {1, 0} ∧
    ({1, 0} : Set (Fin 3)).ncard = 2 := by
  have h : (starGraph (0 : Fin 3)).Adj 0 1 := by decide
  simpa only [Set.image_singleton, Set.ncard_singleton] using
    (vertexCover_branch_on_edge h (le_refl 1)).2.2 {⟨0, zero_ne_one⟩} (by
      unfold IsVertexCover
      decide)
