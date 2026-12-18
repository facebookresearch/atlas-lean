/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ChvatalErdos
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open SimpleGraph

-- On a four-cycle the independence number and vertex connectivity both equal two.
example : (cycleGraph 4).IsHamiltonian := by
  apply isHamiltonian_of_isVertexConnected_indepNum _ (by decide)
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := cycleGraph 4)
  have bound : ∀ t : Finset (Fin 4), (cycleGraph 4).IsIndepSet t → t.card ≤ 2 := by decide
  have hα : (cycleGraph 4).indepNum ≤ 2 := hs.card_eq ▸ bound s hs.1
  have h₂ : (cycleGraph 4).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff]
    decide
  exact ⟨hα.trans_lt h₂.card_gt, fun t ht ↦ h₂.connected_induce_compl t (ht.trans_le hα)⟩

-- The order condition matters: the complete graph on two vertices satisfies the connectivity
-- hypothesis but has no Hamilton cycle.
example : (⊤ : SimpleGraph (Fin 2)).IsVertexConnected (⊤ : SimpleGraph (Fin 2)).indepNum ∧
    ¬ (⊤ : SimpleGraph (Fin 2)).IsHamiltonian := by
  have hα : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := by
    rw [← cliqueNum_compl, compl_top, cliqueNum_bot]
  refine ⟨?_, not_isHamiltonian_of_card_eq_two (by decide)⟩
  rw [hα, isVertexConnected_iff]
  decide
