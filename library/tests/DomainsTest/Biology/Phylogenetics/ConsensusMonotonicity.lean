/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.ConsensusMonotonicity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for monotonic and non-contradictory consensus methods

Rooted trees on four taxa given by their clusters: the star tree and the trees with the cherries
`{0, 1}`, `{0, 2}` and `{1, 2}`. Majority-rule, strict and loose consensus of one profile of three
trees; loose consensus of two profiles of two trees, one refining the other; relabelling by a
transposition; instances of the general results on four taxa, among them a family of regular,
monotonic, non-contradictory consensus methods.
-/

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.Phylogenetics.ConsensusMonotonicity

namespace DomainsTest.Biology.Phylogenetics.ConsensusMonotonicity

/-! ### Trees on four taxa -/

/-- The star tree on four taxa: only the set of all taxa and the singletons. -/
def star4 : Hierarchy (Fin 4) :=
  ⟨{univ, {0}, {1}, {2}, {3}}, by unfold IsHierarchy; decide⟩

/-- The tree with the cherry `{0, 1}`. -/
def cherry01 : Hierarchy (Fin 4) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {0, 1}}, by unfold IsHierarchy; decide⟩

/-- The tree with the cherry `{0, 2}`. -/
def cherry02 : Hierarchy (Fin 4) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {0, 2}}, by unfold IsHierarchy; decide⟩

/-- The tree with the cherry `{1, 2}`. -/
def cherry12 : Hierarchy (Fin 4) :=
  ⟨{univ, {0}, {1}, {2}, {3}, {1, 2}}, by unfold IsHierarchy; decide⟩

/-- The trees with the cherries `{0, 1}`, `{0, 2}` and `{1, 2}` refine the star tree. -/
example : star4 ≤ cherry01 ∧ star4 ≤ cherry02 ∧ star4 ≤ cherry12 := by decide

/-- The trees with the cherries `{0, 1}` and `{0, 2}` do not refine each other. -/
example : ¬ cherry01 ≤ cherry02 ∧ ¬ cherry02 ≤ cherry01 := by decide

/-- The set `{0, 1}` is not compatible with the tree with the cherry `{1, 2}`. -/
example : ¬ IsCompatibleWith {0, 1} cherry12 := by unfold IsCompatibleWith; decide

/-- The set `{0, 1}` is compatible with the star tree, and `{0, 1, 2}` with the trees with the
cherries `{0, 1}` and `{1, 2}`. -/
example : IsCompatibleWith {0, 1} star4 ∧ IsCompatibleWith {0, 1, 2} cherry01 ∧
    IsCompatibleWith {0, 1, 2} cherry12 := by
  unfold IsCompatibleWith; decide

/-- Relabelling the tree with the cherry `{0, 1}` by the transposition of `0` and `2` gives the tree
with the cherry `{1, 2}`. -/
example : cherry01.relabel (Equiv.swap 0 2) = cherry12 := by
  apply Subtype.ext
  decide

/-! ### Majority rule keeps a cluster that strict and loose consensus drop -/

/-- The profile of two copies of the tree with the cherry `{0, 1}` and the tree with the cherry
`{0, 2}`. -/
def profile3 : Fin 3 → Hierarchy (Fin 4) := ![cherry01, cherry01, cherry02]

/-- The cherry `{0, 1}` is a cluster of two of the three trees of `profile3`. -/
theorem card_cherry01 :
    (univ.filter fun i => ({0, 1} : Finset (Fin 4)) ∈ (profile3 i).1).card = 2 := by
  decide

/-- The cherry `{0, 1}` is a cluster of the majority-rule consensus tree of `profile3` with
$p = 60$. -/
example : ({0, 1} : Finset (Fin 4)) ∈ (majorityRule 60 (by norm_num) (by norm_num) profile3).1 := by
  rw [mem_majorityRule, card_cherry01, Fintype.card_fin]
  norm_num

/-- The cherry `{0, 1}` is not a cluster of the majority-rule consensus tree of `profile3` with
$p = 70$. -/
example : ({0, 1} : Finset (Fin 4)) ∉ (majorityRule 70 (by norm_num) (by norm_num) profile3).1 := by
  rw [mem_majorityRule, card_cherry01, Fintype.card_fin]
  norm_num

/-- The cherry `{0, 1}` lies in the strict majority of the cluster sets of `profile3`. -/
example : ({0, 1} : Finset (Fin 4)) ∈ strictMajority fun i => (profile3 i).1 := by decide

/-- The clusters of the majority-rule consensus tree of `profile3` with $p = 60$ lie in the strict
majority of the cluster sets of `profile3`. -/
example : (majorityRule 60 (by norm_num) (by norm_num) profile3).1 ⊆
    strictMajority fun i => (profile3 i).1 :=
  majorityRule_subset_strictMajority _ _ _ _

/-- The cherry `{0, 1}` is not a cluster of the strict consensus tree of `profile3`. -/
example : ({0, 1} : Finset (Fin 4)) ∉ (strictConsensus profile3).1 := by
  rw [mem_strictConsensus]
  decide

/-- The cherry `{0, 1}` is not a cluster of the loose consensus tree of `profile3`. -/
example : ({0, 1} : Finset (Fin 4)) ∉ (looseConsensus profile3).1 := by
  rw [mem_looseConsensus]
  unfold IsCompatibleWith
  decide

/-- The strict consensus tree of `profile3` has the clusters of the star tree. -/
example : (strictConsensus profile3).1 = star4.1 := by decide

/-! ### Loose consensus is not monotonic -/

/-- The profile of the tree with the cherry `{0, 1}` and the star tree. -/
def profileA : Fin 2 → Hierarchy (Fin 4) := ![cherry01, star4]

/-- The profile of the trees with the cherries `{0, 1}` and `{1, 2}`. -/
def profileB : Fin 2 → Hierarchy (Fin 4) := ![cherry01, cherry12]

/-- `profileB` refines `profileA` tree by tree. -/
example : profileA ≤ profileB := by decide

/-- The cherry `{0, 1}` is a cluster of the loose consensus tree of `profileA`. -/
example : ({0, 1} : Finset (Fin 4)) ∈ (looseConsensus profileA).1 := by
  rw [mem_looseConsensus]
  unfold IsCompatibleWith
  decide

/-- The cherry `{0, 1}` is not a cluster of the loose consensus tree of `profileB`. -/
example : ({0, 1} : Finset (Fin 4)) ∉ (looseConsensus profileB).1 := by
  rw [mem_looseConsensus]
  unfold IsCompatibleWith
  decide

/-- Loose consensus of profiles of two rooted trees on four taxa is not monotonic. -/
example : ¬ Monotone (looseConsensus : (Fin 2 → Hierarchy (Fin 4)) → Hierarchy (Fin 4)) :=
  not_monotone_looseConsensus (by decide) (by decide)

/-- Loose consensus of profiles of three rooted trees on three taxa is not monotonic. -/
example : ¬ Monotone (looseConsensus : (Fin 3 → Hierarchy (Fin 3)) → Hierarchy (Fin 3)) :=
  not_monotone_looseConsensus (by decide) (by decide)

/-! ### Instances of the general results -/

/-- Some tree refining the star tree on four taxa is not compatible with `{0, 1}`. -/
example : ∃ T : Hierarchy (Fin 4), star4 ≤ T ∧ ¬ IsCompatibleWith {0, 1} T :=
  exists_le_not_isCompatibleWith star4 (by decide) (by decide) (by unfold IsCompatibleWith; decide)

/-- For profiles of three rooted trees on four taxa, the tree of a monotonic, unanimous consensus
method refines the strict consensus tree. -/
example (P : Fin 3 → Hierarchy (Fin 4)) (φ : (Fin 3 → Hierarchy (Fin 4)) → Hierarchy (Fin 4))
    (hmono : Monotone φ) (hu : IsUnanimous φ) : strictConsensus P ≤ φ P :=
  strictConsensus_le hmono hu P

/-- Majority rule with $p = 60$, for profiles of three rooted trees on four taxa, is
non-contradictory. -/
example : IsNonContradictory
    (majorityRule (α := Fin 4) (ι := Fin 3) 60 (by norm_num) (by norm_num)) :=
  (isCoPareto_majorityRule 60 _ _).isNonContradictory

/-- The set `{1, 2}` is a cluster of the tree with the cherry `{0, 1}` relabelled by the
transposition of `0` and `2`. -/
example : ({1, 2} : Finset (Fin 4)) ∈ (cherry01.relabel (Equiv.swap 0 2)).1 := by
  rw [Hierarchy.mem_relabel]
  decide

/-- For profiles of three rooted trees on four taxa, every cluster of the majority-rule consensus
tree with $p = 60$ is nested with or disjoint from every cluster of the loose consensus tree. -/
example (P : Fin 3 → Hierarchy (Fin 4)) {C D : Finset (Fin 4)}
    (hC : C ∈ (majorityRule 60 (by norm_num) (by norm_num) P).1)
    (hD : D ∈ (looseConsensus P).1) : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D :=
  compatible_of_mem_looseConsensus (monotone_majorityRule _ _ _)
    (isRegular_majorityRule _ _ _).1 P hC hD

/-- Strict consensus of profiles of three rooted trees on four taxa is regular. -/
example : IsRegular (strictConsensus : (Fin 3 → Hierarchy (Fin 4)) → Hierarchy (Fin 4)) :=
  isRegular_strictConsensus

/-- For profiles of two rooted trees on four taxa, a monotonic, non-contradictory consensus method
is co-Pareto. -/
example (φ : (Fin 2 → Hierarchy (Fin 4)) → Hierarchy (Fin 4)) (hmono : Monotone φ)
    (hnc : IsNonContradictory φ) : IsCoPareto φ :=
  hnc.isCoPareto hmono

/-- Some set of taxa compatible with the star tree on four taxa overlaps `{0, 1}` without either
containing the other. -/
example : ∃ D ⊆ (univ : Finset (Fin 4)), IsCompatibleWith D star4 ∧
    ¬ ({0, 1} ⊆ D ∨ D ⊆ {0, 1} ∨ Disjoint {0, 1} D) :=
  exists_crossing_subset star4 (by decide) (by decide) (by unfold IsCompatibleWith; decide)
    (by decide) (subset_univ _)

/-- On four taxa there is a consensus method defined for every profile size that is regular,
monotonic and non-contradictory at every size and differs from strict consensus and from every
majority-rule consensus. -/
example : ∃ Φ : ∀ k : ℕ, (Fin (k + 1) → Hierarchy (Fin 4)) → Hierarchy (Fin 4),
    (∀ k, IsRegular (Φ k) ∧ Monotone (Φ k) ∧ IsNonContradictory (Φ k)) ∧
      Φ ≠ (fun _ => strictConsensus) ∧
      ∀ (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100), Φ ≠ fun _ => majorityRule p hp hp100 :=
  (infinite_isRegular_monotone_isNonContradictory (by decide)).nonempty

end DomainsTest.Biology.Phylogenetics.ConsensusMonotonicity
