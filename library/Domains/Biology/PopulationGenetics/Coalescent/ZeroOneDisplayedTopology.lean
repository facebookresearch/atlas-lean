/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PhyloNetwork
public import Domains.Biology.Phylogenetics.DisplaySwitchings

/-!
# Displayed topology selected by zero-one inheritance

A routing network supplies inheritance probabilities. A rooted binary network on the
same vertices supplies the arcs and leaf labels. Distinct endpoints for distinct arcs
ensure that the two parents of each reticulation are different.
-/

@[expose] public section

open Domains.Biology.Phylogenetics.TreeOfBlobs
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.PhyloNetwork

variable {V X E : Type*} [Fintype V] [Finite E] (N : PhyloNetwork V)
  (B : RootedBinaryNetwork X V E)

/-- On a rooted binary network without parallel arcs, zero-one inheritance selects
exactly one switching. Its retained arcs give the active graph, so all tree edges
remain and at each reticulation only the arc of probability one remains.

Source: The active graph for zero-one inheritance (`PhyloNetwork.isRootedTree_activeGraph`),
for the unique positive incoming edge at each non-root node. -/
theorem existsUnique_switching_activeGraph (hroot : B.root = N.root)
    (hgraph : B.toDigraph = N.G)
    (hsimple : ∀ e f, B.src e = B.src f → B.tgt e = B.tgt f → e = f)
    (h01 : ∀ v u, N.inherit v u = 0 ∨ N.inherit v u = 1) :
    ∃! s : B.Switching, B.switchedDigraph s = N.activeGraph := by
  have ht := N.isRootedTree_activeGraph h01
  have ne (r : B.Reticulation) : r.val ≠ N.root := by
    intro he
    have hc := r.property
    rw [he, ← hroot, B.indeg_root] at hc
    contradiction
  have pick (r : B.Reticulation) :
      ∃ e : {e // B.tgt e = r.val}, N.activeGraph.Adj (B.src e.val) r.val := by
    obtain ⟨u, hu, -⟩ := ht.2.2.1 r.val (ne r)
    have hu' : B.toDigraph.Adj u r.val := hgraph.symm ▸ hu.1
    obtain ⟨e, rfl, he⟩ := hu'
    exact ⟨⟨e, he⟩, hu⟩
  choose s hs using pick
  have arc (r : B.Reticulation) (e : E) (he : B.tgt e = r.val)
      (ha : N.activeGraph.Adj (B.src e) r.val) : e = (s r).val :=
    hsimple _ _ ((ht.2.2.1 _ (ne r)).unique ha (hs r)) (he.trans (s r).property.symm)
  have kept (u v : V) (h : N.activeGraph.Adj u v) : (B.switchedDigraph s).Adj u v := by
    have hB : B.toDigraph.Adj u v := hgraph.symm ▸ h.1
    obtain ⟨e, rfl, he⟩ := hB
    exact ⟨e, rfl, he, fun hr ↦ arc ⟨v, hr⟩ e he h⟩
  refine ⟨s, Digraph.ext ?_, ?_⟩
  · funext u v
    refine propext ⟨fun h ↦ ?_, kept u v⟩
    have hv : v ≠ N.root := by
      rintro rfl
      exact (B.switchedDigraph_isRootedTree s).2.1 u (hroot.symm ▸ h)
    obtain ⟨p, hp, -⟩ := ht.2.2.1 v hv
    exact B.switched_parent_unique (kept p v hp) h ▸ hp
  · intro t ht'
    funext r
    apply Subtype.ext
    apply arc r _ (t r).property
    rw [← ht']
    exact ⟨_, rfl, (t r).property, fun _ ↦ rfl⟩

/-- The selected displayed topology of a zero-one network with labelling `leaf`, represented
by the distinct nonempty sets of labels reachable from vertices in the active graph. The
formula also defines a cluster family for arbitrary inheritance probabilities.

Source: [S. Lutteropp, C. Scornavacca, A. M. Kozlov, B. Morel and A. Stamatakis, *NetRAX:
accurate and fast maximum likelihood phylogenetic network inference* (§2.1, first paragraph
and the construction following Figure 1)][lutteropp2022netrax] (not read; unverified) -/
def selectedDisplayedTopology (leaf : X → V) : Set (Set X) :=
  {A | A.Nonempty ∧ ∃ v, {x | Relation.ReflTransGen N.activeGraph.Adj v (leaf x)} = A}

/-- A switching realizing the active graph displays exactly the selected cluster family. -/
theorem selectedDisplayedTopology_eq_displayedClusters {s : B.Switching}
    (hs : B.switchedDigraph s = N.activeGraph) :
    N.selectedDisplayedTopology B.leaf = B.displayedClusters s := by
  unfold selectedDisplayedTopology RootedBinaryNetwork.displayedClusters
    RootedBinaryNetwork.switchedCluster
  rw [hs]

/-- For a switching realizing the active graph, the selected clusters are exactly those
at labelled leaves and at vertices with two distinct children leading to labels. This
discards dead ends and suppresses single-child paths, including a path at the root. -/
theorem mem_selectedDisplayedTopology_iff {s : B.Switching}
    (hs : B.switchedDigraph s = N.activeGraph) (A : Set X) :
    A ∈ N.selectedDisplayedTopology B.leaf ↔ ∃ v, B.switchedCluster s v = A ∧
      (v ∈ Set.range B.leaf ∨ ∃ a b, a ≠ b ∧ N.activeGraph.Adj v a ∧ N.activeGraph.Adj v b ∧
        (B.switchedCluster s a).Nonempty ∧ (B.switchedCluster s b).Nonempty) := by
  rw [N.selectedDisplayedTopology_eq_displayedClusters B hs, ← hs]
  constructor
  · rintro ⟨hne, v, hv⟩
    induction v using B.wellFounded_flip_adj.induction with
    | h v ih =>
      by_cases hl : v ∈ Set.range B.leaf
      · exact ⟨v, hv, .inl hl⟩
      have first {x : X} (hx : x ∈ B.switchedCluster s v) :
          ∃ a, (B.switchedDigraph s).Adj v a ∧ x ∈ B.switchedCluster s a :=
        (Relation.ReflTransGen.cases_head hx).resolve_left fun he ↦ hl ⟨x, he.symm⟩
      obtain ⟨x, hx⟩ := hne
      obtain ⟨a, ha, hax⟩ := first (hv.symm ▸ hx)
      by_cases hb : ∃ b, a ≠ b ∧ (B.switchedDigraph s).Adj v b ∧ (B.switchedCluster s b).Nonempty
      · obtain ⟨b, hab, hb, hne'⟩ := hb
        exact ⟨v, hv, .inr ⟨a, b, hab, ha, hb, ⟨x, hax⟩, hne'⟩⟩
      apply ih a (B.switchedAdj_le s ha)
      refine Eq.trans (Set.Subset.antisymm (fun _ h ↦ h.head ha) ?_) hv
      intro y hy
      obtain ⟨b, hb', hby⟩ := first hy
      have he : a = b := by_contra fun h ↦ hb ⟨b, h, hb', y, hby⟩
      exact he.symm ▸ hby
  · rintro ⟨v, rfl, h⟩
    refine ⟨?_, v, rfl⟩
    rcases h with ⟨x, rfl⟩ | ⟨a, b, _, ha, _, ⟨x, hx⟩, _⟩
    · exact ⟨x, .refl⟩
    · exact ⟨x, hx.head ha⟩

open Classical in
/-- For a finite, nonempty label set and a binary network without parallel arcs,
`RootedBinaryNetwork.isBinaryHierarchy_displayedClusters` applies to the topology
selected by zero-one inheritance. -/
theorem isBinaryHierarchy_selectedDisplayedTopology [Fintype X] [DecidableEq X] [Nonempty X]
    (hroot : B.root = N.root) (hgraph : B.toDigraph = N.G)
    (hsimple : ∀ e f, B.src e = B.src f → B.tgt e = B.tgt f → e = f)
    (h01 : ∀ v u, N.inherit v u = 0 ∨ N.inherit v u = 1) :
    IsBinaryHierarchy Finset.univ
      (Finset.univ.filter fun C : Finset X ↦ (C : Set X) ∈ N.selectedDisplayedTopology B.leaf) := by
  obtain ⟨s, hs, -⟩ := N.existsUnique_switching_activeGraph B hroot hgraph hsimple h01
  rw [N.selectedDisplayedTopology_eq_displayedClusters B hs]
  exact B.isBinaryHierarchy_displayedClusters s

open RootedBinaryNetwork

/-- For a binary network without parallel arcs and nonempty finite label set, the topology
selected by zero-one inheritance has a binary tree representative, unique up to isomorphism
preserving all labels. The extra leaf `none` marks the root, and `some x` labels taxon `x`. -/
theorem exists_tree_selectedDisplayedTopology {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (D : RootedBinaryNetwork Y V E) (hroot : D.root = N.root) (hgraph : D.toDigraph = N.G)
    (hsimple : ∀ e f, D.src e = D.src f → D.tgt e = D.tgt f → e = f)
    (h01 : ∀ v u, N.inherit v u = 0 ∨ N.inherit v u = 1) :
    ∃ T : UnrootedBinaryTree (Option Y),
      rootedClusterFamily none T = rootAugmentedClusters (N.selectedDisplayedTopology D.leaf) ∧
      ∀ U, rootedClusterFamily none U = rootAugmentedClusters (N.selectedDisplayedTopology D.leaf) →
        T.Iso U := by
  obtain ⟨T, ht⟩ := exists_rootAugmentedTree _
    (N.isBinaryHierarchy_selectedDisplayedTopology D hroot hgraph hsimple h01)
  refine ⟨T, ht, fun U hu ↦ iso_of_clusterSet_eq none ?_⟩
  apply Finset.coe_injective
  exact Set.image_injective.mpr Finset.coe_injective (ht.trans hu.symm)

end MathlibExt.Biology.PopulationGenetics.Coalescent.PhyloNetwork
