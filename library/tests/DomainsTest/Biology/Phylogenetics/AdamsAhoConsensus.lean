/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.AdamsAhoConsensus
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Adams and Aho consensus

Two rooted trees on six taxa given by their clusters: an Adams block, an Aho edge, their Adams and
Aho consensus trees, BUILD on their common triplets, and a cluster of the consensus trees that is
compatible with neither tree. Two rooted trees on four taxa, one refining the other, with their
Adams and Aho consensus trees, and instances of the general results.
-/

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy DisplaysTriplet)
open Domains.Biology.Phylogenetics.ConsensusMonotonicity
  (Hierarchy IsCompatibleWith isCompatibleWith_iff)
open Domains.Biology.Phylogenetics.AdamsAhoConsensus

namespace DomainsTest.Biology.Phylogenetics.AdamsAhoConsensus

/-! ### Two trees on six taxa -/

/-- The tree on six taxa with the clusters `{0, 1}`, `{0, 1, 2}`, `{4, 5}` and `{3, 4, 5}`. -/
def tree1 : Hierarchy (Fin 6) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 1, 2}, {4, 5}, {3, 4, 5}}, by
    unfold IsHierarchy; decide +kernel⟩

/-- The tree on six taxa with the clusters `{0, 4}`, `{0, 3, 4}`, `{1, 5}` and `{1, 2, 5}`. -/
def tree2 : Hierarchy (Fin 6) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 3, 4}, {1, 5}, {1, 2, 5}}, by
    unfold IsHierarchy; decide +kernel⟩

/-- For the profile `(tree1, tree2)`, the Adams block of `1` in the set of all taxa is `{1, 2}`. -/
example : adamsBlock ![tree1, tree2] univ 1 = {1, 2} := by decide

/-- For the profile `(tree1, tree2)`, the Aho edge relation on the set of all taxa holds for `1`
and `2`. -/
example : ahoEdge ![tree1, tree2] univ 1 2 :=
  ahoEdge_iff_displaysTriplet.mpr ⟨3, mem_univ 3, by unfold DisplaysTriplet; decide⟩

/-- The Adams consensus tree of `(tree1, tree2)` has the clusters `{1, 2}` and `{3, 4}` besides the
set of all taxa and the singletons. -/
example : (adamsConsensus ![tree1, tree2]).1 =
    {univ, {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {3, 4}} := by
  decide +kernel

/-- The Aho consensus tree of `(tree1, tree2)` has the clusters `{1, 2}` and `{3, 4}` besides the
set of all taxa and the singletons. -/
example : (ahoConsensus ![tree1, tree2]).1 =
    {univ, {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {3, 4}} := by
  decide +kernel

/-- BUILD on the rooted triplets displayed by both `tree1` and `tree2` returns the clusters of the
Aho consensus tree of `(tree1, tree2)`. -/
example : WantedExt.Biology.AhoTreeCharacterizationWanted.ahoTree
    {t | ∀ i, DisplaysTriplet ((![tree1, tree2] : Fin 2 → Hierarchy (Fin 6)) i).1 t} =
      some (ahoConsensus ![tree1, tree2]).1 :=
  ahoTree_eq_some _

/-- The set `{1, 2}` is compatible with neither `tree1` nor `tree2`. -/
example : ¬ IsCompatibleWith {1, 2} tree1 ∧ ¬ IsCompatibleWith {1, 2} tree2 := by
  rw [isCompatibleWith_iff, isCompatibleWith_iff]
  decide

/-! ### A profile with a coarsest tree -/

/-- The tree on four taxa with the cluster `{0, 1, 2}`. -/
def tree3 : Hierarchy (Fin 4) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {0, 1, 2}}, by unfold IsHierarchy; decide⟩

/-- The tree on four taxa with the clusters `{0, 1}` and `{0, 1, 2}`. -/
def tree4 : Hierarchy (Fin 4) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}}, by unfold IsHierarchy; decide⟩

/-- The Adams consensus tree of the profile `(tree3, tree4)` is `tree3`. -/
example : adamsConsensus ![tree3, tree4] = tree3 :=
  adamsConsensus_eq_of_le (m := 0) (by decide)

/-- The Aho consensus tree of the profile `(tree3, tree4)` is `tree3`. -/
example : ahoConsensus ![tree3, tree4] = tree3 :=
  ahoConsensus_eq_of_le (m := 0) (by decide)

/-! ### Instances of the general results -/

/-- Adams consensus of profiles of two rooted trees on five taxa is not monotonic. -/
example : ¬ Monotone (adamsConsensus : (Fin 2 → Hierarchy (Fin 5)) → Hierarchy (Fin 5)) :=
  not_monotone_adamsConsensus

/-- Aho consensus of profiles of two rooted trees on six taxa is not non-contradictory. -/
example : ¬ Domains.Biology.Phylogenetics.ConsensusMonotonicity.IsNonContradictory
    (ahoConsensus : (Fin 2 → Hierarchy (Fin 6)) → Hierarchy (Fin 6)) :=
  not_isNonContradictory_ahoConsensus

/-- For two profiles of three rooted trees on four taxa, each totally ordered by refinement and the
second refining the first tree by tree, the Adams consensus tree of the second refines that of the
first. -/
example (P P' : Fin 3 → Hierarchy (Fin 4)) (h : P ≤ P')
    (hP : ∀ i j, P i ≤ P j ∨ P j ≤ P i) (hP' : ∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) :
    adamsConsensus P ≤ adamsConsensus P' :=
  adamsConsensus_le_of_chain h hP hP'

end DomainsTest.Biology.Phylogenetics.AdamsAhoConsensus
