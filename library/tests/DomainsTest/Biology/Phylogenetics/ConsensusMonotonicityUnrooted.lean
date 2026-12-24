/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for monotonic and non-contradictory consensus methods for unrooted trees

Unrooted trees on four taxa given by their nontrivial splits: the star tree and the trees with
the split `01 | 23` and with the split `02 | 13`. Majority-rule, strict and loose consensus of one
profile of three trees; relabelling by a transposition; the sides avoiding one taxon; instances of
the general results on four taxa, among them the failure of monotonicity for loose consensus and
for MRC.
-/

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)
open Domains.Biology.Phylogenetics.ConsensusMonotonicity (IsUnanimous)
open Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted

namespace DomainsTest.Biology.Phylogenetics.ConsensusMonotonicityUnrooted

/-! ### Trees on four taxa -/

/-- The star tree on four taxa: no nontrivial split. -/
def star4 : UnrootedTree (Fin 4) :=
  ⟨∅, by simp [IsTreeSplits]⟩

/-- The tree with the split `01 | 23`. -/
def tree01 : UnrootedTree (Fin 4) :=
  ⟨{{0, 1}, {2, 3}}, by unfold IsTreeSplits Compatible; decide⟩

/-- The tree with the split `02 | 13`. -/
def tree02 : UnrootedTree (Fin 4) :=
  ⟨{{0, 2}, {1, 3}}, by unfold IsTreeSplits Compatible; decide⟩

/-- The trees with the splits `01 | 23` and `02 | 13` refine the star tree, and neither refines the
other. -/
example : star4 ≤ tree01 ∧ star4 ≤ tree02 ∧ ¬ tree01 ≤ tree02 ∧ ¬ tree02 ≤ tree01 := by
  decide

/-- The split `01 | 23` is not compatible with the tree with the split `02 | 13`. -/
example : ¬ IsCompatibleWith {0, 1} tree02 := by
  unfold IsCompatibleWith Compatible
  decide

/-- Relabelling the tree with the split `01 | 23` by the transposition of `1` and `2` gives the tree
with the split `02 | 13`. -/
example : tree01.relabel (Equiv.swap 1 2) = tree02 := by
  apply Subtype.ext
  decide

/-- The sides of the splits of `tree01` not containing `3` form a tree anchored at `3`. -/
example : Phylogenetics.MajorityRulePlus.IsTreeOn univ 3 (tree01.1.filter (3 ∉ ·)) :=
  isTreeOn_filter_notMem tree01 3

/-! ### Majority rule keeps a split that strict and loose consensus drop -/

/-- The profile of two copies of `tree01` and one copy of `tree02`. -/
def profile3 : Fin 3 → UnrootedTree (Fin 4) := ![tree01, tree01, tree02]

/-- The split `01 | 23` is a split of two of the three trees of `profile3`. -/
theorem card_tree01 :
    (univ.filter fun i => ({0, 1} : Finset (Fin 4)) ∈ (profile3 i).1).card = 2 := by
  decide

/-- The split `01 | 23` is a split of the majority-rule consensus tree of `profile3` with
$p = 60$. -/
example : ({0, 1} : Finset (Fin 4)) ∈ (majorityRule 60 (by norm_num) profile3).1 := by
  rw [mem_majorityRule, card_tree01, Fintype.card_fin]
  norm_num

/-- The split `01 | 23` is not a split of the strict consensus tree of `profile3`. -/
example : ({0, 1} : Finset (Fin 4)) ∉ (strictConsensus profile3).1 := by
  rw [mem_strictConsensus]
  decide

/-- The split `01 | 23` is not a split of the loose consensus tree of `profile3`. -/
example : ({0, 1} : Finset (Fin 4)) ∉ (looseConsensus profile3).1 := by
  rw [mem_looseConsensus]
  unfold IsCompatibleWith Compatible
  decide

/-! ### Instances of the general results -/

/-- Loose consensus of profiles of two unrooted trees on four taxa is not monotonic. -/
example : ¬ Monotone (looseConsensus : (Fin 2 → UnrootedTree (Fin 4)) → UnrootedTree (Fin 4)) :=
  not_monotone_looseConsensus (by decide) (by decide)

/-- Some tree refining the star tree on four taxa is not compatible with the split `01 | 23`. -/
example : ∃ T : UnrootedTree (Fin 4), star4 ≤ T ∧ ¬ IsCompatibleWith {0, 1} T :=
  exists_le_not_isCompatibleWith star4 (by decide) (by decide)
    (by unfold IsCompatibleWith Compatible; decide)

/-- For profiles of three unrooted trees on four taxa, the tree of a monotonic, unanimous consensus
method refines the strict consensus tree. -/
example (P : Fin 3 → UnrootedTree (Fin 4))
    (φ : (Fin 3 → UnrootedTree (Fin 4)) → UnrootedTree (Fin 4)) (hmono : Monotone φ)
    (hu : IsUnanimous φ) : strictConsensus P ≤ φ P :=
  strictConsensus_le hmono hu P

/-- For profiles of three unrooted trees on four taxa, every split of the majority-rule consensus
tree with $p = 60$ is compatible with every split of the loose consensus tree. -/
example (P : Fin 3 → UnrootedTree (Fin 4)) {A B : Finset (Fin 4)}
    (hA : A ∈ (majorityRule 60 (by norm_num) P).1) (hB : B ∈ (looseConsensus P).1) :
    Compatible A B :=
  compatible_of_mem_looseConsensus (monotone_majorityRule _ _)
    (isRegular_consensus.2 60 (by norm_num) (by norm_num)).1 P hA hB

/-- For profiles of two unrooted trees on four taxa, a monotonic, non-contradictory consensus method
is co-Pareto. -/
example (φ : (Fin 2 → UnrootedTree (Fin 4)) → UnrootedTree (Fin 4)) (hmono : Monotone φ)
    (hnc : IsNonContradictory φ) : IsCoPareto φ :=
  hnc.isCoPareto hmono

/-- For profiles of three unrooted trees on four taxa, every split of an MRC tree is a split of a
tree of the profile. -/
example (P : Fin 3 → UnrootedTree (Fin 4)) (T : UnrootedTree (Fin 4)) (hT : IsMRCTree P T)
    {A : Finset (Fin 4)} (hA : A ∈ T.1) : ∃ i, A ∈ (P i).1 :=
  hT.exists_mem hA

/-- There are profiles of three unrooted trees on four taxa, the second refining the first tree by
tree and each with exactly one MRC tree, such that the MRC tree of the second does not refine that
of the first. -/
example : ∃ P P' : Fin 3 → UnrootedTree (Fin 4), P ≤ P' ∧ ∃ T T' : UnrootedTree (Fin 4),
    (∀ S, IsMRCTree P S ↔ S = T) ∧ (∀ S, IsMRCTree P' S ↔ S = T') ∧ ¬ T ≤ T' :=
  not_monotone_mrc

/-- On four taxa there is a consensus method for unrooted trees defined for every profile size that
is regular, monotonic and non-contradictory at every size and differs from strict consensus and
from every majority-rule consensus. -/
example : ∃ Φ : ∀ k : ℕ, (Fin (k + 1) → UnrootedTree (Fin 4)) → UnrootedTree (Fin 4),
    (∀ k, IsRegular (Φ k) ∧ Monotone (Φ k) ∧ IsNonContradictory (Φ k)) ∧
      Φ ≠ (fun _ => strictConsensus) ∧ ∀ (p : ℝ) (hp : 50 < p), Φ ≠ fun _ => majorityRule p hp :=
  (infinite_isRegular_monotone_isNonContradictory (by decide)).nonempty

end DomainsTest.Biology.Phylogenetics.ConsensusMonotonicityUnrooted
