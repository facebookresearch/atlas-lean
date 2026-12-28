/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.ReconciliationCostNNI
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

open scoped ENNReal NNReal

open Domains.Biology.Phylogenetics.ReconciliationCostNNI
open Domains.Biology.Phylogenetics.ReconciliationCostNNI.GeneTree

namespace ReconciliationCostNNITest

/-- The species tree with root `0` at date `1` and the two leaves `1` and `2` at date `0`. -/
noncomputable def cherry : DatedSpeciesTree (Fin 3) where
  children x := if x = 0 then [1, 2] else []
  date x := if x = 0 then 1 else 0
  date_lt := by
    intro x y hy
    fin_cases x <;> simp at hy
    rcases hy with rfl | rfl <;> simp

theorem cherry_children (x : Fin 3) : cherry.children x = if x = 0 then [1, 2] else [] := rfl

theorem cherry_date (x : Fin 3) : cherry.date x = if x = 0 then 1 else 0 := rfl

/-- A gene tree whose node `1` has the sibling leaf `4` and the child leaves `2` and `3`. -/
def quartet : GeneTree ℕ (Fin 3) := .node 0 (.node 1 (.leaf 2 1) (.leaf 3 2)) (.leaf 4 2)

-- The interchange above node `1` swaps the sibling leaf `4` with the left or the right child of
-- `1`, every subtree keeping its place.
example : quartet.nni 1 false = .node 0 (.node 1 (.leaf 4 2) (.leaf 3 2)) (.leaf 2 1) := rfl

example : quartet.nni 1 true = .node 0 (.node 1 (.leaf 2 1) (.leaf 4 2)) (.leaf 3 2) := rfl

-- The same interchange when node `1` is a right child, and below the root.
example : (GeneTree.node 0 (.leaf 4 2) (.node 1 (.leaf 2 1) (.leaf 3 2)) : GeneTree ℕ (Fin 3)).nni
    1 false = .node 0 (.leaf 2 1) (.node 1 (.leaf 4 2) (.leaf 3 2)) := rfl

example : (GeneTree.node 5 quartet (.leaf 6 1)).nni 1 false =
    .node 5 (.node 0 (.node 1 (.leaf 4 2) (.leaf 3 2)) (.leaf 2 1)) (.leaf 6 1) := rfl

-- The interchange leaves the tree unchanged when the name is the root's (no edge above it), a
-- leaf's (no child subtree to exchange) or no node's.
example : quartet.nni 0 false = quartet ∧ quartet.nni 2 true = quartet ∧
    quartet.nni 9 false = quartet := ⟨rfl, rfl, rfl⟩

-- The root has no contemporary, and the leaf `2` has the leaf `1` as its only contemporary.
theorem not_isContemporary_zero (y : Fin 3) : ¬ cherry.IsContemporary 0 y := by
  fin_cases y <;> simp [DatedSpeciesTree.isContemporary_iff, cherry_date]

theorem isContemporary_two_iff (y : Fin 3) : cherry.IsContemporary 2 y ↔ y = 1 := by
  fin_cases y <;> simp [DatedSpeciesTree.isContemporary_iff, cherry_date]

-- A gene leaf sampled in the species leaf `1`: cost `0` there, a transfer–loss `τ + λ` to reach
-- the other leaf, and a speciation–loss `λ` at the root.
theorem costRow_leaf_one (k : EventCosts) : cherry.costRow k (.leaf 1) 1 = 0 := by
  rw [DatedSpeciesTree.costRow_eq]
  simp [DatedSpeciesTree.costStep, DatedSpeciesTree.costNoTL, cherry_children]

theorem costRow_leaf_two (k : EventCosts) :
    cherry.costRow k (.leaf 1) 2 = ((k.transfer + k.loss : ℝ≥0) : ℝ≥0∞) := by
  rw [DatedSpeciesTree.costRow_eq, DatedSpeciesTree.costStep_eq]
  simp only [isContemporary_two_iff, iInf_iInf_eq_left]
  simp [DatedSpeciesTree.costNoTL, cherry_children]

theorem costRow_leaf_zero (k : EventCosts) : cherry.costRow k (.leaf 1) 0 = k.loss := by
  rw [DatedSpeciesTree.costRow_eq, DatedSpeciesTree.costStep_eq]
  simp only [not_isContemporary_zero, iInf_false, iInf_top, top_add]
  simp [DatedSpeciesTree.costNoTL, cherry_children, costRow_leaf_one, costRow_leaf_two]

example (k : EventCosts) : (GeneTree.leaf (0 : ℕ) (1 : Fin 3)).optimalCost cherry k = 0 := by
  refine le_antisymm ?_ bot_le
  simp only [GeneTree.optimalCost, GeneTree.rootRow]
  exact (iInf_le _ (1 : Fin 3)).trans_eq (costRow_leaf_one k)

-- A gene leaf sampled in the species leaf `2` costs nothing there.
theorem costRow_leaf_two_two (k : EventCosts) : cherry.costRow k (.leaf 2) 2 = 0 := by
  rw [DatedSpeciesTree.costRow_eq]
  simp [DatedSpeciesTree.costStep, DatedSpeciesTree.costNoTL, cherry_children]

-- An internal gene node whose children are leaves sampled in the species leaves `1` and `2` costs
-- nothing at the species root `0`, by a speciation.
example (k : EventCosts) :
    cherry.costRow k (.node (cherry.costRow k (.leaf 1)) (cherry.costRow k (.leaf 2))) 0 = 0 := by
  refine le_antisymm ?_ bot_le
  rw [DatedSpeciesTree.costRow_eq, DatedSpeciesTree.costStep_eq]
  refine (min_le_right _ _).trans ?_
  rw [DatedSpeciesTree.costNoTL_eq]
  refine (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans ?_))
  simp [cherry_children, costRow_leaf_one, costRow_leaf_two_two]

-- The same gene tree, reconciled by a speciation at the species root: a reconciliation of cost `0`.
example (k : EventCosts) :
    (GeneTree.node (0 : ℕ) (.leaf 1 (1 : Fin 3)) (.leaf 2 2)).IsReconciliation cherry
        (fun u => [if u = 0 then 0 else if u = 1 then 1 else 2]) ∧
      (GeneTree.node (0 : ℕ) (.leaf 1 (1 : Fin 3)) (.leaf 2 2)).reconciliationCost cherry k
        (fun u => [if u = 0 then 0 else if u = 1 then 1 else 2]) = 0 := by
  have hsp : cherry.IsSpeciation 0 1 2 := ⟨1, 2, by simp [cherry_children], Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨⟨0, 1, 2, rfl, rfl, rfl, Or.inl hsp⟩, by simp, ⟨rfl, by simp [cherry_children], by simp⟩,
    ⟨rfl, by simp [cherry_children], by simp⟩⟩, ?_⟩
  simp [GeneTree.reconciliationCost, GeneTree.name, DatedSpeciesTree.pathCost,
    DatedSpeciesTree.optNodeCost, DatedSpeciesTree.nodeCost, hsp]

-- With `τ = λ = 0` the sequence `1, 2, 1` (two consecutive transfer–losses) is a reconciliation of
-- the one-leaf gene tree of cost `0`, hence optimal: the condition `τ + λ > 0` of the result on
-- consecutive transfer–losses cannot be dropped.
example : (GeneTree.leaf (0 : ℕ) (1 : Fin 3)).IsReconciliation cherry (fun _ => [1, 2, 1]) ∧
    (GeneTree.leaf (0 : ℕ) (1 : Fin 3)).reconciliationCost cherry ⟨0, 0, 0⟩
      (fun _ => [1, 2, 1]) = 0 ∧
    cherry.IsContemporary 1 2 ∧ cherry.IsContemporary 2 1 := by
  have h₁₂ : cherry.IsContemporary 1 2 := by simp [DatedSpeciesTree.IsContemporary, cherry_date]
  have h₂₁ : cherry.IsContemporary 2 1 := by simp [DatedSpeciesTree.IsContemporary, cherry_date]
  refine ⟨⟨rfl, by simp [cherry_children], ?_⟩, ?_, h₁₂, h₂₁⟩
  · simp [DatedSpeciesTree.IsStep, h₁₂, h₂₁]
  · simp [reconciliationCost, DatedSpeciesTree.pathCost,
      DatedSpeciesTree.stepCost_of_isContemporary _ h₁₂,
      DatedSpeciesTree.stepCost_of_isContemporary _ h₂₁]

-- Locality applied to the sibling leaf `4`, which the interchange moves.
example (k : EventCosts) (x : Fin 3) :
    quartet.costMatrix cherry k 4 x = (quartet.nni 1 false).costMatrix cherry k 4 x :=
  costMatrix_nni_of_not_ancestor cherry k (by decide) 1 false
    (fun s hs => by simp [quartet, subtree?] at hs; subst hs; decide) x

-- Early stopping applied at the root `5`, whose left child `0` lies above the edge `(0, 1)`.
example (k : EventCosts)
    (h : ∀ x, (GeneTree.node 5 quartet (.leaf 6 1)).costMatrix cherry k 0 x ≤
      ((GeneTree.node 5 quartet (.leaf 6 1)).nni 1 false).costMatrix cherry k 0 x) :
    (GeneTree.node 5 quartet (.leaf 6 1)).optimalCost cherry k ≤
      ((GeneTree.node 5 quartet (.leaf 6 1)).nni 1 false).optimalCost cherry k :=
  (costMatrix_le_costMatrix_nni cherry k (u := 5) (t₁ := quartet) (t₂ := .leaf 6 1) (by decide) 1
    false (Or.inl rfl) (by decide) (by decide) h).2

end ReconciliationCostNNITest
