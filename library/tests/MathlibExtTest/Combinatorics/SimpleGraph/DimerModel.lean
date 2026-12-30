/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DimerModel

/-!
# Tests for dimer configurations and the dimer partition function

Graphs with no dimer configuration, the empty graph, a single edge, and the 4-cycle with its two
dimer configurations.
-/

namespace MathlibExtTest.Combinatorics.SimpleGraph.DimerModel

open Finset _root_.SimpleGraph

-- The graph on two vertices with no edge has no dimer configuration, so its partition function
-- is zero.
example : (⊥ : SimpleGraph (Fin 2)).dimerConfigurations = ∅ := by
  refine eq_empty_of_forall_notMem fun M hM => ?_
  obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.1 (mem_dimerConfigurations.1 hM) 0
  exact M.adj_sub hw

example (wt : (⊥ : SimpleGraph (Fin 2)).edgeSet → ℝ) :
    (⊥ : SimpleGraph (Fin 2)).dimerPartitionFunction wt = 0 := by
  rw [dimerPartitionFunction_eq_sum]
  exact sum_eq_zero fun s hs => absurd (card_pos.2 ⟨s, hs⟩) (by decide)

-- An odd number of vertices admits no dimer configuration.
example : (⊤ : SimpleGraph (Fin 3)).dimerConfigurations = ∅ := by
  refine eq_empty_of_forall_notMem fun M hM => ?_
  have h := (mem_dimerConfigurations.1 hM).even_card
  rw [Fintype.card_fin] at h
  exact absurd h (by decide)

example (wt : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℝ) :
    (⊤ : SimpleGraph (Fin 3)).dimerPartitionFunction wt = 0 := by
  rw [dimerPartitionFunction_eq_sum]
  exact sum_eq_zero fun s hs => absurd (card_pos.2 ⟨s, hs⟩) (by decide)

-- With no vertices, the empty configuration is the only one and the partition function is one.
example : #(⊥ : SimpleGraph (Fin 0)).dimerConfigurations = 1 := by
  rw [card_dimerConfigurations]
  decide

example (wt : (⊥ : SimpleGraph (Fin 0)).edgeSet → ℝ) :
    (⊥ : SimpleGraph (Fin 0)).dimerPartitionFunction wt = 1 := by
  rw [dimerPartitionFunction_eq_sum, sum_eq_single_of_mem ∅ (by decide)
    fun b hb hne => absurd (card_le_one.1 (by decide) b hb _ (by decide)) hne]
  exact prod_eq_one fun e _ => absurd e.2 (by simp)

-- A single edge is the only dimer configuration of the complete graph on two vertices, and the
-- partition function is its weight.
example : #(⊤ : SimpleGraph (Fin 2)).dimerConfigurations = 1 := by
  rw [card_dimerConfigurations]
  decide

example (wt : (⊤ : SimpleGraph (Fin 2)).edgeSet → ℝ) :
    (⊤ : SimpleGraph (Fin 2)).dimerPartitionFunction wt = wt ⟨s(0, 1), by simp⟩ := by
  rw [dimerPartitionFunction_eq_sum, sum_eq_single_of_mem {s(0, 1)} (by decide)
    fun b hb hne => absurd (card_le_one.1 (by decide) b hb _ (by decide)) hne]
  exact prod_eq_single_of_mem _ (by decide)
    fun b hb hne => absurd (card_le_one.1 (by decide) b hb _ (by decide)) hne

-- The 4-cycle `0 - 1 - 2 - 3 - 0`.
private abbrev cycle4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => (i.val + 1) % 4 = j.val

-- The 4-cycle has exactly two dimer configurations, its partition function with unit weights is
-- two, and the Boltzmann measure with unit weights gives each configuration probability `1 / 2`.
private theorem card_dimerConfigurations_cycle4 : #cycle4.dimerConfigurations = 2 := by
  rw [card_dimerConfigurations]
  decide

example : cycle4.dimerPartitionFunction (fun _ => 1) = 2 := by
  rw [dimerPartitionFunction_one, card_dimerConfigurations_cycle4]
  norm_num

example (hne : cycle4.dimerConfigurations.Nonempty) (M : cycle4.dimerConfigurations) :
    cycle4.dimerMeasure (fun _ => 1) (fun _ => one_pos) hne M = 2⁻¹ := by
  rw [dimerMeasure_one, card_dimerConfigurations_cycle4]
  norm_num

end MathlibExtTest.Combinatorics.SimpleGraph.DimerModel
