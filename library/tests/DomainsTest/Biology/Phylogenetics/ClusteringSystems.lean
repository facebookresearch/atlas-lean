/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ClusteringSystems

/-! # Tests for clustering systems of networks

Two clustering systems: the three clusters of two taxa, which are closed, and seven clusters of
four taxa, two of which meet in a set that is not a cluster. A network on two taxa with a hybrid
leaf and a shortcut, its clusters, and the removal of the shortcut and the contraction of an arc.
A directed triangle has a shortcut, and expanding the hybrid vertices adds an arc from each new
vertex to its hybrid vertex. -/

namespace DomainsTest.Biology.Phylogenetics.ClusteringSystems

open Domains.Biology.Phylogenetics.ClusteringSystems
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)

/-- The clustering system $\{\{0\}, \{1\}, \{0, 1\}\}$ on two taxa. -/
private def pair : Finset (Finset (Fin 2)) := {{0}, {1}, Finset.univ}

private theorem isClusteringSystem_pair : IsClusteringSystem pair := by
  refine ⟨by decide, by decide, by decide⟩

/-- The Hasse diagram of `pair` is a regular network whose clustering system is `pair`. -/
example : IsNetwork (hasse pair) (hasseLeaf isClusteringSystem_pair) ∧
    clusters (hasse pair) (hasseLeaf isClusteringSystem_pair) = pair ∧
    IsRegularNetwork (hasse pair) (hasseLeaf isClusteringSystem_pair) :=
  (hasse_isRegularNetwork_and_unique.{0, 0} isClusteringSystem_pair).1

/-- In the Hasse diagram of `pair`, the root $\{0, 1\}$ covers the leaf $\{0\}$. -/
example : (hasse pair).Adj ⟨Finset.univ, by decide⟩ (hasseLeaf isClusteringSystem_pair 0) := by
  decide

/-- In the Hasse diagram of `pair`, the leaf $\{0\}$ is the least common ancestor of the taxon
`0`. -/
example : IsLca (hasse pair) (hasseLeaf isClusteringSystem_pair) {0}
    (hasseLeaf isClusteringSystem_pair 0) := by
  refine ⟨by rw [descendantTaxa_hasse]; rfl, fun y hy hA => ?_⟩
  rw [reflTransGen_hasse_iff] at hy
  rw [descendantTaxa_hasse] at hA
  exact le_antisymm hy hA

/-- The root of the Hasse diagram of `pair` is not a least common ancestor of the taxon `0`: the
leaf $\{0\}$ below it also contains `0`. -/
example : ¬ IsLca (hasse pair) (hasseLeaf isClusteringSystem_pair) {0}
    ⟨Finset.univ, by decide⟩ := by
  rintro ⟨-, h⟩
  have := h (hasseLeaf isClusteringSystem_pair 0)
    (reflTransGen_hasse_iff.mpr (by decide)) (by rw [descendantTaxa_hasse]; rfl)
  exact absurd (congrArg Subtype.val this) (by decide)

/-- `pair` is closed, so its Hasse diagram is an lca-network. -/
example : IsLcaNetwork (hasse pair) (hasseLeaf isClusteringSystem_pair) :=
  isLcaNetwork_hasse isClusteringSystem_pair (by unfold IsIntersectionClosed; decide)

/-- Seven clusters on four taxa, in which $\{0, 1, 2\}$ and $\{1, 2, 3\}$ meet in $\{1, 2\}$. -/
private def overlapping : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1, 2}, {1, 2, 3}, Finset.univ}

private theorem isClusteringSystem_overlapping : IsClusteringSystem overlapping := by
  refine ⟨by decide, by decide, by decide⟩

/-- `overlapping` is not closed. -/
example : ¬ IsIntersectionClosed overlapping := by
  unfold IsIntersectionClosed
  decide

/-- No lca-network has the clustering system `overlapping`. -/
example : ¬ ∃ (W : Type) (_ : Fintype W) (G : Digraph W) (_ : DecidableRel G.Adj)
    (lab : Fin 4 → W), IsNetwork G lab ∧ IsLcaNetwork G lab ∧ clusters G lab = overlapping := by
  rw [← (isIntersectionClosed_iff_exists_isLcaNetwork isClusteringSystem_overlapping).1]
  unfold IsIntersectionClosed
  decide

/-- The network with arcs `0 → 1`, `0 → 3`, `1 → 2` and `1 → 3`. -/
private def kiteGraph : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4))

private instance instDecidableRelKiteGraphAdj : DecidableRel kiteGraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ _))

/-- The taxa `0` and `1` label the vertices `2` and `3`. -/
private def kiteLab (x : Fin 2) : Fin 4 := ⟨x.val + 2, by omega⟩

/-- `kiteGraph` with its labels, as a labelled digraph. -/
private abbrev kite : LabelledDigraph (Fin 2) where
  V := Fin 4
  G := kiteGraph
  lab := kiteLab

/-- `kiteGraph` is a network on the two taxa: its arcs increase the vertex, `0` is its only vertex
without a parent, and `2` and `3` are its vertices without children. -/
private theorem isNetwork_kite : IsNetwork kiteGraph kiteLab := by
  refine ⟨Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 4).symm)
    (by unfold Digraph.IsTopologicalOrder; decide), by decide, by decide, ?_⟩
  simp only [Set.mem_range]
  decide

/-- The clusters of `kiteGraph` form a clustering system. -/
example : IsClusteringSystem (clusters kiteGraph kiteLab) :=
  isClusteringSystem_clusters isNetwork_kite

/-- The vertex `3` has the two parents `0` and `1`, so it is a hybrid vertex. -/
example : IsHybrid kiteGraph 3 := by
  rw [IsHybrid, inDegree, Nat.card_eq_fintype_card]
  decide

/-- The arc `0 → 3` is a shortcut, through `1`, so removing it is a reduction step; the arcs
`0 → 1` and `0 → 3` of the result are respectively kept and gone. -/
example : ReductionStep kite (kite.removeArc 0 3) ∧
    (kite.removeArc 0 3).G.Adj (0 : Fin 4) (1 : Fin 4) ∧
    ¬ (kite.removeArc 0 3).G.Adj (0 : Fin 4) (3 : Fin 4) := by
  refine ⟨.removeShortcut kite 0 3 ⟨by decide, 1, by decide, by decide,
    Relation.ReflTransGen.single (by decide)⟩, ?_⟩
  simp only [LabelledDigraph.removeArc, kite, kiteGraph]
  decide

/-- Contracting the arc `1 → 2` merges `1` into `2`: the arcs `0 → 2`, `2 → 3` and `0 → 3`
remain, and neither a loop at `2` nor an arc `3 → 2` appears. -/
example : let N := kite.contract (1 : Fin 4) (2 : Fin 4) (by decide)
    N.G.Adj (⟨0, by decide⟩ : {y : Fin 4 // y ≠ 1}) ⟨2, by decide⟩ ∧
    N.G.Adj (⟨2, by decide⟩ : {y : Fin 4 // y ≠ 1}) ⟨3, by decide⟩ ∧
    N.G.Adj (⟨0, by decide⟩ : {y : Fin 4 // y ≠ 1}) ⟨3, by decide⟩ ∧
    ¬ N.G.Adj (⟨2, by decide⟩ : {y : Fin 4 // y ≠ 1}) ⟨2, by decide⟩ ∧
    ¬ N.G.Adj (⟨3, by decide⟩ : {y : Fin 4 // y ≠ 1}) ⟨2, by decide⟩ := by
  simp only [LabelledDigraph.contract, kite, kiteGraph]
  decide

/-- The directed triangle `0 → 1 → 2` with the arc `0 → 2`. -/
private def triangle : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

/-- The arc `0 → 2` of the triangle is a shortcut, through `1`. -/
example : IsShortcut triangle 0 2 :=
  ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), 1, Or.inl ⟨rfl, rfl⟩, by decide,
    Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- The arc `0 → 1` of the triangle is not a shortcut: the only other child of `0` is `2`, from
which no arc leaves. -/
example : ¬ IsShortcut triangle 0 1 := by
  rintro ⟨-, b, hb, hne, hreach⟩
  rcases hb with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
  · exact hne rfl
  · exact absurd h (by decide)
  · rcases hreach.cases_head with h | ⟨c, hc, -⟩
    · exact absurd h (by decide)
    · rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- Expanding the hybrid vertices of a digraph adds an arc from the new vertex of each hybrid
vertex to that vertex. -/
example {V : Type} [Finite V] (G : Digraph V) (w : {w : V // IsHybrid G w}) :
    (expandHybrids G).Adj (.inr w) (.inl w.1) :=
  rfl

end DomainsTest.Biology.Phylogenetics.ClusteringSystems
