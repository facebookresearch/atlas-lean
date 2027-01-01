/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RegularDiracCyclicSubsetsErdosProblem622
import MathlibExt.GraphTheory.RegularDiracCyclic.CrossMatching
import MathlibExt.GraphTheory.RegularDiracCyclic.Stability
import MathlibExt.GraphTheory.RegularDiracCyclic.SamplingMoments
import MathlibExt.GraphTheory.RegularDiracCyclic.SubsetImbalance
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Cycle counts, stability, and crossing matchings

The complete graph on four vertices has four cyclic triples and one cyclic quadruple; the
singleton graph has none. Other examples check concrete stability thresholds at order
100 and the matching guarantee across a singleton cut of the four-vertex complete graph.
Two four-vertex sampling examples check the exact imbalance count and fourth moment.
-/

open MathlibExt.GraphTheory.RegularDiracCyclicSubsetsErdosProblem622Wanted

private theorem count_top (V : Type*) [Fintype V] : cyclicSubsetCount (⊤ : SimpleGraph V) =
    (Finset.univ.filter (fun S : Finset V ↦ 3 ≤ S.card)).card := by
  classical
  rw [cyclicSubsetCount_eq_card_filter_induce]
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
  have ht : (⊤ : SimpleGraph V).induce (S : Set V) = ⊤ := by
    apply SimpleGraph.induce_eq_top.mpr
    intro x _ y _ hne
    exact hne
  rw [ht]
  exact SimpleGraph.isHamiltonian_top (α := ↥(S : Set V)) (hS.trans_eq (Fintype.card_coe S).symm)

/-- The four triples and the full vertex set are the five cycle supports of `K₄`. -/
private theorem cyclicSubsetCount_complete_four :
    cyclicSubsetCount (⊤ : SimpleGraph (Fin 4)) = 5 := by
  rw [count_top]
  decide

example : Classical.choose regularDiracManyCyclicSubsets_holds ≤ (5 : ℝ) / 16 := by
  have hK : Classical.choose regularDiracManyCyclicSubsets_holds * (2 : ℝ) ^ (2 * 2) ≤
      cyclicSubsetCount (⊤ : SimpleGraph (Fin 4)) :=
    (Classical.choose_spec regularDiracManyCyclicSubsets_holds).2 2 (by decide) ⊤ (fun v ↦ by
      rw [SimpleGraph.ncard_neighborSet]
      change (SimpleGraph.completeGraph (Fin 4)).degree v = 3
      simp)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  simpa only [cyclicSubsetCount_complete_four, Nat.cast_ofNat,
    show (2 : ℝ) ^ (2 * 2) = 16 by norm_num] using hK

example : cyclicSubsetCount (⊤ : SimpleGraph (Fin 1)) = 0 := by
  rw [count_top]
  decide

example (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] (hd : ∀ v, 49 ≤ G.degree v)
    (hcut : ∀ A B : Finset (Fin 100), A.card = 45 → B.card = 45 →
      45 < (G.interedges A B).card) : G.IsHamiltonian := by
  exact G.isHamiltonian_of_large_cuts (by decide) hd (by decide) (by decide) (by decide) hcut

example : ∃ M : ((⊤ : SimpleGraph (Fin 4)).between (↑({0} : Finset (Fin 4)) : Set (Fin 4))
    (↑({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Subgraph, M.IsMatching ∧ 1 ≤ M.edgeSet.ncard := by
  let A : Finset (Fin 4) := {0}
  have hd (v : Fin 4) : (⊤ : SimpleGraph (Fin 4)).degree v = 2 + 1 := by
    change (SimpleGraph.completeGraph (Fin 4)).degree v = 3
    simp
  obtain ⟨M, hM, hsize⟩ := (⊤ : SimpleGraph (Fin 4)).exists_large_crossing_matching
    (n := 2) (by decide) hd A
  have hmin : 1 ≤ min (Nat.sqrt 2) (min A.card Aᶜ.card) := by
    simp only [A, Finset.card_singleton, Finset.card_compl, Fintype.card_fin]
    exact le_min (Nat.le_sqrt.mpr (by decide)) (by decide)
  exact ⟨M, hM, hmin.trans hsize⟩

open Finset

example : ((univ : Finset (Finset (Fin 4))).filter (fun S ↦
    (S ∩ {0,1}).card + (({0,1} : Finset (Fin 4))ᶜ \ S).card = 2)).card = 6 := by
  rw [card_filter_cut_imbalance]
  decide

example : (∑ S : Finset (Fin 4), (2 * ((S ∩ {0,1}).card : ℝ) - 2) ^ 4) = 128 := by
  have h := sum_fourth_subset_count ({0,1} : Finset (Fin 4))
  norm_num [Finset.card_insert_of_notMem] at h
  exact h
