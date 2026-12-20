/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson.Interface

import Mathlib.Tactic

open MathlibExt.GameTheory.LemkeHowson Finset SimpleGraph

/-- A segment: two vertices, joined by an edge, labelled `{0}` and `{1}`. -/
def segOne : LabeledGraph (Fin 2) (Fin 2) 1 where
  graph := ⊤
  label := fun v => {v}
  card_label := fun v => card_singleton v
  label_injective := fun _ _ h => singleton_injective h
  encard_neighborSet := fun v => by
    rw [Nat.cast_one, Set.encard_eq_one]
    fin_cases v
    · exact ⟨1, by ext w; fin_cases w <;> simp⟩
    · exact ⟨0, by ext w; fin_cases w <;> simp⟩
  existsUnique_pivot := fun v k hk => by
    rw [mem_singleton] at hk
    subst hk
    fin_cases k
    · refine ⟨1, ⟨by simp, by decide⟩, fun w hw => ?_⟩
      fin_cases w
      · simp at hw
      · rfl
    · refine ⟨0, ⟨by simp, by decide⟩, fun w hw => ?_⟩
      fin_cases w
      · rfl
      · simp at hw

/-- Two segments with the artificial pair `(0, 1)`. For the missing label `0`, the
configurations are `(0, 1)` and `(1, 0)` (completely labelled) and `(1, 1)` (label `1`
shared), forming the path `(0, 1) - (1, 1) - (1, 0)`. -/
def twoSegments : LabeledGraphPair (Fin 2) (Fin 2) (Fin 2) 1 1 where
  card_labels := rfl
  left := segOne
  right := segOne
  artificial := (0, 1)
  label_artificial := by decide

theorem one_one_mem : ((1 : Fin 2), (1 : Fin 2)) ∈ twoSegments.configurations 0 := by
  change univ.erase 0 ⊆ ({1} ∪ {1} : Finset (Fin 2))
  decide

theorem one_one_not_completelyLabeled : ¬ twoSegments.IsCompletelyLabeled (1, 1) := by
  change ¬ ({1} ∪ {1} : Finset (Fin 2)) = univ
  decide

theorem zero_one_mem : ((0 : Fin 2), (1 : Fin 2)) ∈ twoSegments.configurations 0 :=
  LabeledGraphPair.IsCompletelyLabeled.mem_configurations (P := twoSegments) (c := (0, 1)) twoSegments.label_artificial 0

/-- The shared-label configuration `(1, 1)` has degree two. -/
example [Fintype ((twoSegments.configGraph 0).neighborSet ⟨(1, 1), one_one_mem⟩)] :
    (twoSegments.configGraph 0).degree ⟨(1, 1), one_one_mem⟩ = 2 :=
  (twoSegments.degree_configGraph_eq_two_iff 0 ⟨(1, 1), one_one_mem⟩).2
    one_one_not_completelyLabeled

/-- The artificial pair `(0, 1)` has degree one. -/
example [Fintype ((twoSegments.configGraph 0).neighborSet ⟨(0, 1), zero_one_mem⟩)] :
    (twoSegments.configGraph 0).degree ⟨(0, 1), zero_one_mem⟩ = 1 :=
  twoSegments.degree_configGraph_artificial 0 ⟨(0, 1), zero_one_mem⟩ rfl

/-- The pair `(0, 0)` is not a configuration for the missing label `0`. -/
example : ((0 : Fin 2), (0 : Fin 2)) ∉ twoSegments.configurations 0 := by
  change ¬ univ.erase 0 ⊆ ({0} ∪ {0} : Finset (Fin 2))
  decide

#print axioms LabeledGraphPair.IsCompletelyLabeled.mem_configurations
#print axioms LabeledGraphPair.IsCompletelyLabeled.disjoint
#print axioms LabeledGraphPair.card_inter_eq_one
#print axioms LabeledGraphPair.finite_neighborSet_configGraph
#print axioms LabeledGraphPair.degree_configGraph_le_two
#print axioms LabeledGraphPair.degree_configGraph_eq_one_iff
#print axioms LabeledGraphPair.degree_configGraph_eq_two_iff
#print axioms LabeledGraphPair.degree_configGraph_artificial
