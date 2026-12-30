/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.OptimalRootingConsensus
import Mathlib.Tactic.NormNum

/-! Tests for root placements on a four-leaf gene tree. -/

open Finset MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.OptimalRootingConsensus
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
  (internalNodes mem_internalNodes)

-- With constant costs all five edges minimize, and the consensus is a star.
example (T : UnrootedBinaryTree (Fin 4)) :
    let R := clusterSet T 0
    ∃ hne : R.Nonempty, R.card = 5 ∧
      internalNodes (consensus T 0 R Subset.rfl hne).1 = {univ} := by
  intro R
  have hc : R.card = 5 := by
    have h := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet T 0)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    unfold R
    omega
  obtain ⟨hr, hne, -, hbound⟩ :=
    (strict_consensus_of_optimal_gene_tree_rootings T 0 (fun _ => (0 : ℕ))).2.2.1
  simp only [le_refl, implies_true, filter_true] at hr hne hbound
  refine ⟨hne, hc, ?_⟩
  apply (eq_of_subset_of_card_le _ _).symm
  · exact singleton_subset_iff.mpr (mem_internalNodes.mpr
      ⟨(consensus T 0 R Subset.rfl hne).2.1, by simp⟩)
  · rw [card_singleton]
    change (internalNodes (consensus T 0 R Subset.rfl hne).1).card ≤
      Fintype.card (Fin 4) - 1 - R.card / 2 at hbound
    rw [hc, Fintype.card_fin] at hbound
    exact hbound

-- A three-edge placement can still retain one proper internal cluster.
example : ∃ T : UnrootedBinaryTree (Fin 4), ∃ R : Finset (Finset (Fin 4)),
    ∃ hr : R ⊆ clusterSet T 0, ∃ hne : R.Nonempty, R.card = 3 ∧
      (internalNodes (consensus T 0 R hr hne).1).card = 2 := by
  have hne : (univ.erase (0 : Fin 4)).Nonempty := ⟨1, by decide⟩
  obtain ⟨H, hh, -⟩ := exists_isBinaryHierarchy_superset hne (F := ∅) (by simp) (by simp)
  obtain ⟨T, ht⟩ := exists_clusterSet_eq 0 H hh
  have hc := IsBinaryHierarchy.card_add_one hh
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc
  refine ⟨T, ?_⟩
  have h := (strict_consensus_of_optimal_gene_tree_rootings T 0 card).2.2.2 3
    (by decide) (by rw [ht]; omega)
  rw [Fintype.card_fin] at h
  exact h

-- Two minima at the first edge, one at the second, none at the third. Identifier 0
-- occurs at both minimizing edges. The two counts must not be collapsed into one.
private def dataSet : Recs (Fin 3) Bool (Fin 3) where
  valid e := if e = {1} then {0, 1} else if e = {2} then {0} else {2}
  counts p _ := if p.2 = 2 then 2 else 1
  event p _ := p.2
  maps p _ := decide (p.1 = {1})

example :
    let E : Finset (Finset (Fin 3)) := {{1}, {2}, {1, 2}}
    let P := optimalPairs E dataSet (fun _ => 1)
    P.card = 3 ∧ P.image Sigma.fst = {{1}, {2}} ∧
      frequency P dataSet.event univ 0 = 2 / 3 ∧ frequency P dataSet.maps univ true = 2 / 3 := by
  intro E P
  have hall : E.sigma dataSet.valid = {⟨{1}, 0⟩, ⟨{1}, 1⟩, ⟨{2}, 0⟩, ⟨{1, 2}, 2⟩} := by
    unfold E
    decide
  have he : P = {⟨{1}, 0⟩, ⟨{1}, 1⟩, ⟨{2}, 0⟩} := by
    unfold P optimalPairs
    rw [hall]
    norm_num [filter_insert, filter_singleton, dataSet, forall_mem_insert]
  have hcard : P.card = 3 := by rw [he]; decide
  have hevent : (P.filter fun p => dataSet.event p univ = 0).card = 2 := by rw [he]; decide
  have hmap : (P.filter fun p => dataSet.maps p univ = true).card = 2 := by rw [he]; decide
  refine ⟨hcard, by rw [he]; decide, ?_, ?_⟩ <;> norm_num [frequency, hcard, hevent, hmap]

example (T : UnrootedBinaryTree (Fin 3)) :
    (optimalPairs (clusterSet T 0) dataSet (fun _ => 1)).Nonempty := by
  have hv (e : Finset (Fin 3)) (_ : e ∈ clusterSet T 0) : (dataSet.valid e).Nonempty := by
    dsimp [dataSet]
    split_ifs <;> simp
  exact (reconciliation_summary T 0 dataSet (fun _ => 1) hv).1
