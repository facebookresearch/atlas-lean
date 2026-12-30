/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.RobinsonFouldsSupertreeSupport
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for Robinson–Foulds supertrees and bipartition support

Two source trees on the taxa `{0, 1, 2, 3, 4}`: the quartet `01|23` on `{0, 1, 2, 3}` and the
quartet `03|14` on `{0, 1, 3, 4}`, each with its leaf `0` as anchor. Their bipartitions, trivial
ones included, are computed. The rooted binary tree `(((0, 1), 2), (3, 4))` on all five taxa is
supported by all five bipartitions of the first quartet and by the four trivial bipartitions of
the second, and the support, 9, is also the sum of the supports of its four tripartitions. On the
subset `{0, 1, 2}` the decomposition still holds. On `{0, 1}`, the bipartition `{0, 1} | {2, 3}`
of the first quartet has the part `{0, 1}` as a clade of the restriction, but its other part has
no leaf in `{0, 1}`: it does not support the tree and is assigned to no node.

Unrooted binary trees are built from their clusters seen from the taxon `0`. The unrooted version
of `(((0, 1), 2), (3, 4))` is at Robinson–Foulds distance 0 from the first quartet and 2 from the
second, and its support, 9, is that of its rooted version; the tree with the bipartitions
`14 | 023` and `23 | 014` is at distance 0 from both quartets, has support 10, the largest
possible, and is a Robinson–Foulds supertree, while the first tree is not. On a source tree with
all five taxa, the distance between the two trees is their Robinson–Foulds distance, 4. A source
tree with a single leaf has no bipartition, and the first tree is at distance 0 from it. For each
bipartition of the first quartet, whose leaves lie in the leaf set of the rooted tree
`(((0, 1), 2), (3, 4))`, supporting that rooted tree is the source's condition that one part is the
trace of a cluster.

Inputs outside the modelled domain, on the taxa `{0, 1, 2}`: for `L = {0, 2}` and the empty side
`C = ∅`, the rooted support condition holds for the rooted binary tree `(0, 1)` on `{0, 1}`, and
the assignment condition holds for `L`, `C` and the clusters `{0}`, `{1}` of the children of its
root, although `[∅, L]` is not a bipartition; the empty set is a bipartition of no source tree on
these taxa. For the three-leaf star, the source tree on `{0, 1, 2}` with no nontrivial
bipartition, the overlapping pair `{0, 1}`, `{1, 2}` has support 2, although it is a tripartition
of no family of subsets of `{0, 1, 2}`.
-/

open Phylogenetics.MajorityRulePlus (InputTree Profile IsTreeOn)
open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
  (IsBinaryHierarchy UnrootedBinaryTree clusterSet exists_clusterSet_eq)
open Cslib.Bioinformatics.Phylogenetics.Splits (edgeSplits splitSet splitSet_eq_edgeSplits rfDist)
open Domains.Biology.Phylogenetics.RobinsonFouldsSupertreeSupport
open scoped symmDiff

namespace RobinsonFouldsSupertreeSupportTest

-- The two source trees: index `0` is the quartet `01|23` on `{0, 1, 2, 3}` and index `1` the
-- quartet `03|14` on `{0, 1, 3, 4}`, both anchored at the leaf `0`.
private def profile : Profile (Fin 2) (Fin 5) where
  tree i := if i = 0 then
      ⟨{0, 1, 2, 3}, 0, {{2, 3}}, by unfold IsTreeOn Compatible; decide⟩
    else
      ⟨{0, 1, 3, 4}, 0, {{1, 4}}, by unfold IsTreeOn Compatible; decide⟩
  covers := by decide

-- The clusters of the rooted binary tree `(((0, 1), 2), (3, 4))`.
private def clusters : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 1, 2}, {3, 4}, Finset.univ}

-- The clusters of the rooted binary tree `((0, 1), 2)` on `{0, 1, 2}`.
private def clusters012 : Finset (Finset (Fin 5)) := {{0}, {1}, {2}, {0, 1}, {0, 1, 2}}

-- The clusters of the rooted binary tree `(0, 1)` on `{0, 1}`.
private def clusters01 : Finset (Finset (Fin 5)) := {{0}, {1}, {0, 1}}

/-! ### Bipartitions of the source trees -/

-- Four trivial bipartitions and the nontrivial one, each by its part without the anchor `0`.
example : bipartitions (profile.tree 0) = {{1}, {2}, {3}, {1, 2, 3}, {2, 3}} := by decide

example : bipartitions (profile.tree 1) = {{1}, {3}, {4}, {1, 3, 4}, {1, 4}} := by decide

-- A source tree on two leaves has a single bipartition.
example : bipartitions (⟨{0, 4}, 0, ∅, by unfold IsTreeOn Compatible; decide⟩ : InputTree (Fin 5)) =
    {{4}} := by decide

/-! ### Rooted support and its decomposition on all the taxa -/

private theorem isBinaryHierarchy_clusters : IsBinaryHierarchy Finset.univ clusters :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

-- `03|14` is the only unsupported bipartition: neither `{1, 4}` nor `{0, 3}` is a clade of the
-- restriction of `(((0, 1), 2), (3, 4))` to `{0, 1, 3, 4}`, which is `((0, 1), (3, 4))`.
example : ¬RootedSupports Finset.univ clusters (profile.tree 1).leaves {1, 4} := by decide

example : RootedSupports Finset.univ clusters (profile.tree 0).leaves {2, 3} := by decide

-- For each bipartition of the first quartet, whose leaves lie in the leaf set of the rooted tree,
-- supporting the rooted tree is the source's condition that one part is the trace of a cluster.
example : ∀ C ∈ bipartitions (profile.tree 0),
    (RootedSupports Finset.univ clusters (profile.tree 0).leaves C ↔
      ∃ D ∈ clusters, (profile.tree 0).leaves ∩ D = C ∨
        (profile.tree 0).leaves ∩ D = (profile.tree 0).leaves \ C) :=
  fun _ hC => rootedSupports_iff_of_subset (Finset.subset_univ _) hC

example : rootedSupport profile Finset.univ clusters = 9 := by decide

-- The four internal nodes, by their pairs of children.
example : tripartitions clusters =
    {s({0}, {1}), s({0, 1}, {2}), s({3}, {4}), s({0, 1, 2}, {3, 4})} := by decide

-- One tripartition for each of the four clusters with at least two taxa.
example : (tripartitions clusters).card = (clusters.filter fun P => 1 < P.card).card :=
  card_tripartitions isBinaryHierarchy_clusters

-- Assigned to the node with children `{0}`, `{1}`: from each quartet, the bipartitions with parts
-- `{1}` and `{0}`. To the node with children `{0, 1}`, `{2}`: the bipartitions `2 | 013` and
-- `01 | 23` of the first quartet. To the node with children `{3}`, `{4}`: the bipartitions
-- `3 | 014` and `4 | 013` of the second quartet. To the root: the bipartition `3 | 012` of the
-- first quartet.
example : tripartitionSupport profile s({0}, {1}) = 4 := by decide

example : tripartitionSupport profile s({0, 1}, {2}) = 2 := by decide

example : tripartitionSupport profile s({3}, {4}) = 2 := by decide

example : tripartitionSupport profile s({0, 1, 2}, {3, 4}) = 1 := by decide

example : ∑ s ∈ tripartitions clusters, tripartitionSupport profile s = 9 := by decide

example : rootedSupport profile Finset.univ clusters =
    ∑ s ∈ tripartitions clusters, tripartitionSupport profile s :=
  rootedSupport_eq_sum_tripartitionSupport profile isBinaryHierarchy_clusters

/-! ### Trees on fewer taxa -/

example : rootedSupport profile {0, 1, 2} clusters012 = 6 := by decide

example : ∑ s ∈ tripartitions clusters012, tripartitionSupport profile s = 6 := by decide

-- The part `{0, 1}` of `01|23` is a clade of the restriction of `(0, 1)` to `{0, 1, 2, 3}`, but the
-- other part has no leaf in `{0, 1}`: the bipartition does not support the tree and no node of the
-- tree is assigned it.
example : ∃ D ∈ clusters01,
    (profile.tree 0).leaves ∩ D = (profile.tree 0).leaves \ {2, 3} := by decide

example : ¬RootedSupports {0, 1} clusters01 (profile.tree 0).leaves {2, 3} := by decide

example : tripartitions clusters01 = {s({0}, {1})} := by decide

example : ¬AssignedTo (profile.tree 0).leaves {2, 3} {0} {1} := by decide

/-! ### Unrooted trees: distance, support and the supertree criterion -/

-- The clusters, seen from the taxon `0`, of the unrooted version of `(((0, 1), 2), (3, 4))`, whose
-- nontrivial bipartitions are `01 | 234` and `012 | 34`.
private def unrootedFrom0 : Finset (Finset (Fin 5)) :=
  {{1}, {2}, {3}, {4}, {2, 3, 4}, {3, 4}, {1, 2, 3, 4}}

-- The same for the unrooted tree with the nontrivial bipartitions `14 | 023` and `23 | 014`, which
-- displays both quartets.
private def bothQuartetsFrom0 : Finset (Finset (Fin 5)) :=
  {{1}, {2}, {3}, {4}, {1, 4}, {2, 3}, {1, 2, 3, 4}}

-- Both source trees are anchored at `0`, so a tree's distance to them is a computation on its
-- clusters seen from `0`.
private theorem sourceRFDist_eq_of_clusterSet {T : UnrootedBinaryTree (Fin 5)}
    {K : Finset (Finset (Fin 5))} (hT : clusterSet T 0 = K) (i : Fin 2) :
    sourceRFDist T (profile.tree i) = ((((K.image ((profile.tree i).leaves ∩ ·)).filter
      (·.Nonempty))) ∆ bipartitions (profile.tree i)).card := by
  have ha : (profile.tree i).anchor = 0 := by
    simp only [profile]
    split <;> rfl
  rw [sourceRFDist, ha, hT]

-- Each source tree has four leaves and five bipartitions, so for every binary tree `U` the
-- per-tree identity gives `2 · support + RF(U, 𝒯) = 2 · (5 + 5)`.
private theorem two_mul_bipartitionSupport_add_rfScore (U : UnrootedBinaryTree (Fin 5)) :
    2 * bipartitionSupport profile U + rfScore profile U = 20 := by
  have e0 := sourceRFDist_add_two_mul_card_supports U (profile.tree 0)
  have e1 := sourceRFDist_add_two_mul_card_supports U (profile.tree 1)
  have c0 : (bipartitions (profile.tree 0)).card = 5 ∧ (profile.tree 0).leaves.card = 4 := by
    decide
  have c1 : (bipartitions (profile.tree 1)).card = 5 ∧ (profile.tree 1).leaves.card = 4 := by
    decide
  rw [c0.1, c0.2] at e0
  rw [c1.1, c1.2] at e1
  simp only [bipartitionSupport, rfScore, Fin.sum_univ_two]
  omega

-- The unrooted version of `(((0, 1), 2), (3, 4))` is at distance 0 from the first quartet and 2
-- from the second, has support 9, as its rooted version does, and is no Robinson–Foulds supertree;
-- the tree displaying both quartets has distance 0 and support 10, the most possible, and is one.
example : ∃ T T' : UnrootedBinaryTree (Fin 5),
    sourceRFDist T (profile.tree 0) = 0 ∧ sourceRFDist T (profile.tree 1) = 2 ∧
    bipartitionSupport profile T = 9 ∧ rootedSupport profile Finset.univ clusters = 9 ∧
    bipartitionSupport profile T' = 10 ∧ ¬IsRFSupertree profile T ∧ IsRFSupertree profile T' := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq (0 : Fin 5) unrootedFrom0
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨T', hT'⟩ := exists_clusterSet_eq (0 : Fin 5) bothQuartetsFrom0
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have d0 : sourceRFDist T (profile.tree 0) = 0 := by
    rw [sourceRFDist_eq_of_clusterSet hT]; decide
  have d1 : sourceRFDist T (profile.tree 1) = 2 := by
    rw [sourceRFDist_eq_of_clusterSet hT]; decide
  have d0' : sourceRFDist T' (profile.tree 0) = 0 := by
    rw [sourceRFDist_eq_of_clusterSet hT']; decide
  have d1' : sourceRFDist T' (profile.tree 1) = 0 := by
    rw [sourceRFDist_eq_of_clusterSet hT']; decide
  have score : ∀ U : UnrootedBinaryTree (Fin 5),
      rfScore profile U = sourceRFDist U (profile.tree 0) + sourceRFDist U (profile.tree 1) :=
    fun U => Fin.sum_univ_two _
  have sT := two_mul_bipartitionSupport_add_rfScore T
  have sT' := two_mul_bipartitionSupport_add_rfScore T'
  rw [score, d0, d1] at sT
  rw [score, d0', d1'] at sT'
  -- Observation 2: the edge splits of `T` come from the clusters of the rooted tree.
  have hE : edgeSplits T =
      clusters.erase Finset.univ ∪ (clusters.erase Finset.univ).image (·ᶜ) := by
    rw [← splitSet_eq_edgeSplits T 0, splitSet, hT]
    decide
  refine ⟨T, T', d0, d1, by omega, ?_, by omega, fun h => ?_, ?_⟩
  · rw [rootedSupport_eq_bipartitionSupport profile hE]
    omega
  · have := h T'
    rw [score, score, d0, d1, d0', d1'] at this
    omega
  · refine (isRFSupertree_iff_forall_bipartitionSupport_le profile T').mpr fun U => ?_
    have := two_mul_bipartitionSupport_add_rfScore U
    omega

-- On a source tree with all five taxa whose bipartitions are those of the tree displaying both
-- quartets, the distance from the unrooted version of `(((0, 1), 2), (3, 4))` is the
-- Robinson–Foulds distance between the two binary trees, 4.
example : ∃ T : UnrootedBinaryTree (Fin 5), sourceRFDist T
    ⟨Finset.univ, 0, {{1, 4}, {2, 3}}, by unfold IsTreeOn Compatible; decide⟩ = 4 := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq (0 : Fin 5) unrootedFrom0
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨T', hT'⟩ := exists_clusterSet_eq (0 : Fin 5) bothQuartetsFrom0
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨T, ?_⟩
  rw [sourceRFDist_eq_rfDist T T' _ rfl (by rw [hT']; decide), rfDist, hT, hT']
  decide

-- A source tree with a single leaf has no bipartition, and the unrooted version of
-- `(((0, 1), 2), (3, 4))` is at distance 0 from it.
example : bipartitions (⟨{0}, 0, ∅, by unfold IsTreeOn Compatible; decide⟩ : InputTree (Fin 5)) =
    ∅ := by decide

example : ∃ T : UnrootedBinaryTree (Fin 5),
    sourceRFDist T ⟨{0}, 0, ∅, by unfold IsTreeOn Compatible; decide⟩ = 0 := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq (0 : Fin 5) unrootedFrom0
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨T, ?_⟩
  unfold sourceRFDist
  dsimp only
  rw [hT]
  decide

/-! ### Inputs outside the modelled domain -/

-- The clusters of the rooted binary tree `(0, 1)` on `{0, 1}`, among the taxa `{0, 1, 2}`.
private def clusters01Fin3 : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 1}}

-- For `L = {0, 2}` and the empty side `C = ∅`, both conditions hold, the assignment one for the
-- children `{0}` and `{1}` of the root of `(0, 1)`, although `[∅, L]` is not a bipartition.
example : RootedSupports ({0, 1} : Finset (Fin 3)) clusters01Fin3 {0, 2} ∅ := by decide

example : AssignedTo ({0, 2} : Finset (Fin 3)) ∅ {0} {1} := by decide

-- The empty set is a bipartition of no source tree on the taxa `{0, 1, 2}`.
example (t : InputTree (Fin 3)) : ∅ ∉ bipartitions t := fun h =>
  Finset.not_nonempty_empty (mem_bipartitions.mp h).2.1

-- The three-leaf star: the source tree on `{0, 1, 2}` with no nontrivial bipartition.
private def star : Profile (Fin 1) (Fin 3) where
  tree _ := ⟨{0, 1, 2}, 0, ∅, by unfold IsTreeOn Compatible; decide⟩
  covers := by decide

-- The overlapping pair `{0, 1}`, `{1, 2}` has support 2, from the bipartitions `2 | 01` and
-- `12 | 0`, although it is a tripartition of no family of subsets of `{0, 1, 2}`.
example : tripartitionSupport star s({0, 1}, {1, 2}) = 2 := by decide

example (H : Finset (Finset (Fin 3))) : s({0, 1}, {1, 2}) ∉ tripartitions H := by
  rw [mem_tripartitions]
  rintro ⟨A₁, -, A₂, -, hd, -, he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hd (by decide)

end RobinsonFouldsSupertreeSupportTest
