/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.ConnectivityQueryAdversary

open Cslib.QueryComplexity Cslib.QueryComplexity.ConnectivityAdversary StatMech.OSSS SimpleGraph

-- Measuring distinct queried pairs matters: even a tree that asks the same question
-- ten times cannot solve connectivity on three vertices by doing so.
example (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) (T : DecisionTree (⊤ : SimpleGraph (Fin 3)).edgeSet)
    (h : ∀ x, T.queried x ⊆ {e}) : ¬T.Computes (connectedBit (V := Fin 3)) := by
  intro ht
  obtain ⟨x, _, hx⟩ := queries_every_pair T ht
  have hle := Finset.card_le_card (h x)
  rw [hx, Finset.card_univ, Finset.card_singleton, ← edgeFinset_card,
    card_edgeFinset_top_eq_card_choose_two] at hle
  exact (by decide : ¬(3 ≤ 1)) hle

-- The answer on an all-zero assignment is false when there is more than one vertex.
example : connectedBit (V := Fin 3) (fun _ ↦ false) = false := by
  classical
  simp [connectedBit, SimpleGraph.connected_bot_iff, not_subsingleton_iff_nontrivial]
  infer_instance

-- Ten edge queries on five vertices, versus zero when there is only one vertex.
example : decisionTreeDepth (connectedBit (V := Fin 5)) = 10 := exact_depth
example : decisionTreeDepth (connectedBit (V := Fin 1)) = 0 := exact_depth
