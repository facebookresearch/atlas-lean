/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.HeapGraph
import Mathlib.Data.Finset.Basic

namespace Cslib.IMP.Tests

open Relation

-- Two roots (0 and 4), a fork at 0, a two-edge walk to 2, and an isolated non-root 5.
private def branchingHeap : HeapGraph Nat where
  cells := {0, 1, 2, 3, 4, 5}
  graph.Adj a b := (a.val = 0 ∧ (b.val = 1 ∨ b.val = 3)) ∨ (a.val = 1 ∧ b.val = 2)
  roots := {a | a.val = 0 ∨ a.val = 4}

private abbrev BranchingCell := {a // a ∈ branchingHeap.cells}

private def firstRoot : BranchingCell := ⟨0, by decide⟩
private def middle : BranchingCell := ⟨1, by decide⟩
private def target : BranchingCell := ⟨2, by decide⟩
private def otherSuccessor : BranchingCell := ⟨3, by decide⟩
private def secondRoot : BranchingCell := ⟨4, by decide⟩
private def isolated : BranchingCell := ⟨5, by decide⟩

private theorem firstRoot_mem : firstRoot ∈ branchingHeap.roots := Or.inl rfl
private theorem secondRoot_mem : secondRoot ∈ branchingHeap.roots := Or.inr rfl

private theorem firstEdge : branchingHeap.graph.Adj firstRoot middle :=
  Or.inl ⟨rfl, Or.inl rfl⟩

private theorem secondEdge : branchingHeap.graph.Adj middle target := Or.inr ⟨rfl, rfl⟩

example :
    branchingHeap.graph.Adj firstRoot middle ∧ branchingHeap.graph.Adj firstRoot otherSuccessor :=
  ⟨firstEdge, Or.inl ⟨rfl, Or.inr rfl⟩⟩

example : ¬ branchingHeap.graph.Adj firstRoot target := by
  change ¬ ((0 = 0 ∧ (2 = 1 ∨ 2 = 3)) ∨ (0 = 1 ∧ 2 = 2))
  decide

example : ¬ branchingHeap.graph.Adj middle firstRoot := by
  change ¬ ((1 = 0 ∧ (0 = 1 ∨ 0 = 3)) ∨ (1 = 1 ∧ 0 = 2))
  decide

example : (6 : Nat) ∉ branchingHeap.cells := by decide

-- Independent walks, before using the heap-specific reachability API.
example : ReflTransGen branchingHeap.graph.Adj secondRoot secondRoot := .refl

private theorem twoEdges : ReflTransGen branchingHeap.graph.Adj firstRoot target :=
  (ReflTransGen.single firstEdge).tail secondEdge

private theorem noWalkToIsolated (r : BranchingCell) (hr : r ∈ branchingHeap.roots) :
    ¬ ReflTransGen branchingHeap.graph.Adj r isolated := by
  intro h
  rcases h.cases_tail with h | ⟨p, _, hp⟩
  · subst r
    exact (by decide : ¬ ((5 : Nat) = 0 ∨ 5 = 4)) hr
  · change (p.val = 0 ∧ (5 = 1 ∨ 5 = 3)) ∨ (p.val = 1 ∧ 5 = 2) at hp
    simp at hp

-- Client checks use the public characterization, without unfolding `HeapGraph.Reachable`.
example : branchingHeap.Reachable secondRoot :=
  HeapGraph.reachable_iff.mpr ⟨secondRoot, secondRoot_mem, .refl⟩

example : branchingHeap.Reachable target :=
  HeapGraph.reachable_iff.mpr ⟨firstRoot, firstRoot_mem, twoEdges⟩

example : ¬ branchingHeap.Reachable isolated := by
  rw [HeapGraph.reachable_iff]
  rintro ⟨r, hr, h⟩
  exact noWalkToIsolated r hr h

private def rootlessHeap : HeapGraph Nat where
  cells := {0, 1}
  graph.Adj a b := a.val ≠ b.val
  roots := ∅

private def cycleStart : {a // a ∈ rootlessHeap.cells} := ⟨0, by decide⟩
private def cycleNext : {a // a ∈ rootlessHeap.cells} := ⟨1, by decide⟩

example :
    rootlessHeap.graph.Adj cycleStart cycleNext ∧ rootlessHeap.graph.Adj cycleNext cycleStart := by
  change (0 : Nat) ≠ 1 ∧ (1 : Nat) ≠ 0
  decide

example (v : {a // a ∈ rootlessHeap.cells}) : ¬ rootlessHeap.Reachable v := by
  rw [HeapGraph.reachable_iff]
  rintro ⟨r, hr, _⟩
  exact Set.notMem_empty r hr

private def emptyHeap : HeapGraph Nat where
  cells := ∅
  graph.Adj _ _ := False
  roots := ∅

example : IsEmpty {a // a ∈ emptyHeap.cells} :=
  ⟨fun v => Finset.notMem_empty v.val v.property⟩

end Cslib.IMP.Tests
