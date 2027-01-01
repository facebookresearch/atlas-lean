/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.VertexCoverIsolated
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Isolated vertex deletion at budgets zero and one -/

open SimpleGraph

-- The empty cover of the induced graph lifts to a cover of the singleton at budget zero.
example : ∃ C : Finset (Fin 1), (⊥ : SimpleGraph (Fin 1)).IsVertexCover ↑C ∧ C.card ≤ 0 := by
  apply (exists_isVertexCover_iff_induce_compl_singleton_of_degree_eq_zero
    (⊥ : SimpleGraph (Fin 1)) 0 (by simp) 0).mpr
  exact ⟨∅, fun {_ _} h => h.elim, le_rfl⟩

-- Deleting vertex 2 leaves the edge between 0 and 1 covered by vertex 0.
example : ∃ C : Finset ({2}ᶜ : Set (Fin 3)),
    ((edge (0 : Fin 3) 1).induce {2}ᶜ).IsVertexCover ↑C ∧ C.card ≤ 1 := by
  have isolated : (edge (0 : Fin 3) 1).degree 2 = 0 := by
    simp [degree_eq_zero_iff_notMem_support, mem_support, edge_adj]
  apply (exists_isVertexCover_iff_induce_compl_singleton_of_degree_eq_zero
    (edge (0 : Fin 3) 1) 2 isolated 1).mp
  refine ⟨{0}, ?_, by decide⟩
  intro i j hij
  rcases (edge_adj _ _ _ _).mp hij with ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩ <;> simp
