/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Ore
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph

-- The endpoints of P₃ have degree sum n-1. Adding their edge produces K₃ and changes
-- Hamiltonicity, so the local lemma cannot use n-1 as its general threshold.
example : (pathGraph 3).degree 0 + (pathGraph 3).degree 2 = 2 ∧
    ¬ (pathGraph 3).IsHamiltonian ∧ (pathGraph 3 ⊔ edge 0 2).IsHamiltonian := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle 0
    exact isAcyclic_pathGraph 3 p hp.isCycle
  · have eq : pathGraph 3 ⊔ edge 0 2 = cycleGraph 3 := by
      ext i j; revert i j
      simp only [sup_adj, edge_adj]; decide +kernel
    rw [eq]; exact isHamiltonian_cycleGraph (by decide)

-- Adding a diagonal to C₄ satisfies the lemma exactly at the four-vertex threshold.
example : (cycleGraph 4 ⊔ edge 0 2).IsHamiltonian ↔ (cycleGraph 4).IsHamiltonian := by
  apply isHamiltonian_sup_edge_iff_of_degree_sum _ (by decide) (by decide)
  simp [cycleGraph_degree_three_le]
