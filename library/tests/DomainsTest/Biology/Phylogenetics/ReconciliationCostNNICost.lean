/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.ReconciliationCostNNICost
import Mathlib.Tactic.FinCases

open Domains.Biology.Phylogenetics.ReconciliationCostNNI
open Domains.Biology.Phylogenetics.ReconciliationCostNNI.Cost

namespace ReconciliationCostNNICostTest

/-- The species tree with root `0` at date `1` and leaves `1` and `2` at date `0`. -/
noncomputable def rooted : DatedSpeciesTree (Fin 3) where
  children x := if x = 0 then [1, 2] else []
  date x := if x = 0 then 1 else 0
  date_lt := by
    intro x y hy
    fin_cases x <;> simp at hy
    rcases hy with rfl | rfl <;> simp

/-- The enumeration listing the two leaves before the root. -/
def byDate : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
  (Equiv.mk (fun x : Fin 3 => x + 2) (fun x => x + 1) (by decide) (by decide)).trans
    (finCongr (Fintype.card_fin 3).symm)

/-- A gene tree with root `0`, an internal node `1` over the leaves `2` and `3`, and the leaf
`4`. -/
def cherryGene : GeneTree ℕ (Fin 3) := .node 0 (.node 1 (.leaf 2 1) (.leaf 3 2)) (.leaf 4 2)

-- Leaves have height `0`, and the node `1` sits one level below the root.
example : height cherryGene = 2 := rfl

example : (subtreeList cherryGene).length = 5 := rfl

-- The two leaves come before the root, so the enumeration is by non-decreasing dates.
example : IsDateOrder rooted byDate := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [rooted, byDate, Fin.le_def]

-- The record of the root of the species tree is the last one, with the leaves as its children.
example (κ : EventCosts) :
    (input 0 rooted κ cherryGene [(1, false)] byDate).ptrField 2 (.inl .child₁) = some 0 ∧
      (input 0 rooted κ cherryGene [(1, false)] byDate).ptrField 2 (.inl .next) = none := by
  simp [input_ptrField, rooted, byDate]

-- Record `3` is the gene root; its children are the records `4` (node `1`) and `7` (leaf `4`).
example (κ : EventCosts) :
    (input 0 rooted κ cherryGene [(1, false)] byDate).ptrField 3 (.inl .left) = some 4 ∧
      (input 0 rooted κ cherryGene [(1, false)] byDate).ptrField 3 (.inl .right) = some 7 := by
  simp [input_ptrField, cherryGene, subtreeList, GeneTree.names_node, GeneTree.names_leaf,
    GeneTree.name_node, GeneTree.name_leaf]

-- The candidate record `8` points to the record of node `1` and has direction `0`.
example (κ : EventCosts) :
    (input 0 rooted κ cherryGene [(1, false)] byDate).ptrField 8 (.inl .lower) = some 4 ∧
      (input 0 rooted κ cherryGene [(1, false)] byDate).scalarField 8 (.inl .dir) = 0 := by
  simp [input_ptrField, input_scalarField, cherryGene, GeneTree.names_node, GeneTree.names_leaf]

end ReconciliationCostNNICostTest
