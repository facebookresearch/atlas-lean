/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TwoDTree
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Tests for 2d-tree orders and edge counts -/

open SimpleGraph

-- The initial edge alone suffices.
example : (⊤ : SimpleGraph (Fin 2)).IsTwoDTree := by
  refine .ofOrder (Equiv.refl _) le_rfl ?_
  simp only [Equiv.refl_apply, top_adj, Nat.card_eq_fintype_card]
  decide

-- In a triangle, every cord is present.
example : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
  have h : (⊤ : SimpleGraph (Fin 3)).IsTwoDTree := by
    refine .ofOrder (Equiv.refl _) (by decide) ?_
    simp only [Equiv.refl_apply, top_adj, Nat.card_eq_fintype_card]
    decide
  rw [h.ncard_edgeSet, Nat.card_fin]

-- The last vertex can have two nonadjacent earlier neighbours (2 and 3).
example : (fromRel fun i j : Fin 5 =>
    (i < 2 ∧ j < 4) ∨ (2 ≤ i ∧ i < 4 ∧ j = 4)).IsTwoDTree := by
  refine .ofOrder (Equiv.refl _) (by decide) ?_
  simp only [Equiv.refl_apply, fromRel_adj, Nat.card_eq_fintype_card]
  decide

-- A fourth vertex joined to all three earlier vertices is not permitted.
example : ¬(⊤ : SimpleGraph (Fin 4)).IsTwoDTree := by
  intro h
  have card := h.ncard_edgeSet
  rw [Nat.card_fin, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_edgeSet,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at card
  exact absurd card (by decide)
