/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.ZeroOneDisplayedTopology
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A reticulation at 2 inherits from 1. Deleting the arc from 0 to 2 leaves a unary root. -/

open Domains.Biology.Phylogenetics.TreeOfBlobs
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.ZeroOneDisplayedTopology

private def parents : Fin 5 → Finset (Fin 5) := ![∅, {0}, {0, 1}, {1}, {2}]

private def chosen : Fin 5 → Fin 5 := ![0, 0, 1, 1, 2]

private noncomputable def routing : PhyloNetwork (Fin 5) where
  root := 0
  parents := parents
  prop v u := if v ≠ 0 ∧ u = chosen v then 1 else 0
  parents_root := rfl
  card_parents := by decide
  prop_nonneg := by intros; split <;> simp
  prop_eq_zero := by
    intro v u hu
    split
    · rename_i h
      exfalso
      exact hu (by rw [h.2]; fin_cases v <;> simp_all [parents, chosen])
    · rfl
  sum_prop := by
    intro v hv
    fin_cases v <;> simp_all [parents, chosen]
  wf := Subrelation.wf (r := fun u v : Fin 5 ↦ (u : ℕ) < v)
    (by unfold Subrelation; decide) (measure fun u : Fin 5 ↦ (u : ℕ)).wf
  time _ := 0
  time_le _ _ _ := le_rfl

private def src : Fin 5 → Fin 5 := chosen
private def tgt : Fin 5 → Fin 5 := ![1, 2, 2, 3, 4]

private theorem arcs : ∀ u v, (∃ e, src e = u ∧ tgt e = v) ↔ u ∈ parents v := by decide

private def binary : RootedBinaryNetwork (Fin 2) (Fin 5) (Fin 5) where
  root := 0
  leaf := ![3, 4]
  src := src
  tgt := tgt
  leaf_injective := by unfold Function.Injective; decide
  mem_range_leaf := by
    simp only [Set.mem_range, Nat.card_eq_fintype_card]
    decide
  indeg_root := by rw [Nat.card_eq_fintype_card]; decide
  outdeg_root := by rw [Nat.card_eq_fintype_card]; decide
  degree_cases := by simp only [Nat.card_eq_fintype_card]; decide
  acyclic v h := routing.isAcyclic v (h.mono (fun u w ↦ (arcs u w).mp) v v)

private theorem same : binary.toDigraph = routing.G :=
  Digraph.ext (funext fun u ↦ funext fun v ↦ propext (arcs u v))

private theorem simple :
    ∀ e f, binary.src e = binary.src f → binary.tgt e = binary.tgt f → e = f := by decide

private theorem zeroOne : ∀ v u, routing.inherit v u = 0 ∨ routing.inherit v u = 1 := by
  intro v u
  simp only [PhyloNetwork.inherit, routing]
  split <;> simp

example : ∀ v, routing.activeGraph.Adj 0 v ↔ v = 1 := by
  intro v
  fin_cases v <;> simp [PhyloNetwork.activeGraph, PhyloNetwork.toDigraph,
    PhyloNetwork.inherit, routing, chosen, parents]

example : ∃! s : binary.Switching, binary.switchedDigraph s = routing.activeGraph :=
  routing.existsUnique_switching_activeGraph binary rfl same simple zeroOne

open Classical in
example : IsBinaryHierarchy Finset.univ (Finset.univ.filter fun C : Finset (Fin 2) ↦
    (C : Set (Fin 2)) ∈ routing.selectedDisplayedTopology binary.leaf) :=
  routing.isBinaryHierarchy_selectedDisplayedTopology binary rfl same simple zeroOne

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.ZeroOneDisplayedTopology
