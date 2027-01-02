/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ClusteringSystems
public import Domains.Biology.Phylogenetics.LabellableNetworks
public import Domains.Biology.Phylogenetics.MuDistance
public import WantedExt.Biology.TreeSiblingNetworkBoundsWanted

/-!
# The μ-distance is a metric on tree-sibling time-consistent networks

Networks are the leaf-labelled rooted digraphs of
`WantedExt.Biology.TreeSiblingNetworkBoundsWanted`: vertices `Fin m`, a root, and leaves (the
sinks) labelled bijectively by `Fin n`, with index `i` representing taxon `i + 1`. The
μ-vectors, μ-representations and the μ-distance are those of
`Domains.Biology.Phylogenetics.MuDistance`.

## References

* [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
  tree-sibling phylogenetic networks* (§§2–5)][cardona2008distance]
-/

@[expose] public section

namespace WantedExt.Biology.MuDistanceMetricWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (LeafLabelled LeafLabelledIso)
open Domains.Biology.Phylogenetics.ClusteringSystems (clusters)
open Domains.Biology.Phylogenetics.LabellableNetworks (Network)
open Domains.Biology.Phylogenetics.MuDistance
open WantedExt.Biology.PhylogeneticShapleyWanted (descendantTaxa)
open WantedExt.Biology.TreeSiblingNetworkBoundsWanted
open scoped symmDiff

variable {n : ℕ}

/-- **The μ-distance is a metric on sbTSTC networks.** A phylogenetic network on
$1, \ldots, n$ is a finite rooted directed acyclic graph whose leaves (the sinks) are
bijectively labelled; tree nodes (at most one parent) never have exactly one child, and hybrid
nodes (at least two parents) have exactly one child, which is a tree node. It is sbTSTC
(`IsSbTSTC`) if every hybrid node has exactly two parents and a sibling that is a tree node,
and there is a natural-number time assignment that is zero at the root, unchanged along arcs
into hybrid nodes and strictly increasing along arcs into tree nodes. The μ-vector of a vertex
counts its directed paths to each leaf, the μ-representation is the multiset of the μ-vectors
of all vertices, and `muDistance` is the size of the multiset symmetric difference of two
μ-representations. Isomorphism (`LeafLabelledIso`) is a bijection of the vertices carrying
arcs to arcs and fixing the root and every leaf label; networks with different numbers of
vertices are not isomorphic.

The statement has three parts.

1. On sbTSTC networks the μ-distance is a metric up to isomorphism: $d_\mu \ge 0$;
   $d_\mu(N_1, N_2) = 0$ if and only if $N_1 \cong N_2$; $d_\mu$ is symmetric; and
   $d_\mu(N_1, N_3) \le d_\mu(N_1, N_2) + d_\mu(N_2, N_3)$.
2. On rooted phylogenetic trees (phylogenetic networks with no hybrid node), the μ-vector of
   every vertex is the indicator vector of its cluster, the set of leaf labels it reaches, and
   the μ-distance equals the rooted Robinson–Foulds distance $|\mathcal C(T_1) \,\triangle\,
   \mathcal C(T_2)|$, the number of clusters (`clusters`) of exactly one of the two trees.
3. On tree-child networks the μ-distance is a metric up to isomorphism in the same sense. A
   tree-child network is a phylogenetic network that is tree-child in the sense of
   `LabellableNetworks.Network.IsTreeChild`: every vertex with a child has a child that is not
   a reticulation (a vertex with two distinct parents), that is, a child that is a tree node; no
   binarity is assumed. The network is read as a `LabellableNetworks.Network` on the same arcs
   and root, with leaf `i` (for `1 ≤ i ≤ n`) the leaf labelled by index `i - 1`; the leaf map
   plays no part in the tree-child condition.

Source: [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
tree-sibling phylogenetic networks* (§§2–5, Lemmas 3–4, Proposition 5,
Theorem 6)][cardona2008distance]. -/
theorem_wanted mu_distance_is_a_metric_on_tree_sibling_time_consistent_networks :
    (∀ {m₁ m₂ m₃ : ℕ} (N₁ : LeafLabelled m₁ n) (N₂ : LeafLabelled m₂ n)
        (N₃ : LeafLabelled m₃ n), IsSbTSTC N₁ → IsSbTSTC N₂ → IsSbTSTC N₃ →
      0 ≤ muDistance N₁ N₂ ∧
        (muDistance N₁ N₂ = 0 ↔
          ∃ h : m₁ = m₂, LeafLabelledIso (h ▸ N₁ : LeafLabelled m₂ n) N₂) ∧
        muDistance N₁ N₂ = muDistance N₂ N₁ ∧
        muDistance N₁ N₃ ≤ muDistance N₁ N₂ + muDistance N₂ N₃) ∧
    (∀ {m₁ : ℕ} (T : LeafLabelled m₁ n), IsPhylogeneticNetwork T →
      (∀ v, IsTreeNode T.val.1 v) → ∀ u i,
        muVector T u i = if i ∈ descendantTaxa T.val.1 T.val.2.2 u then 1 else 0) ∧
    (∀ {m₁ m₂ : ℕ} (T₁ : LeafLabelled m₁ n) (T₂ : LeafLabelled m₂ n),
      IsPhylogeneticNetwork T₁ → (∀ v, IsTreeNode T₁.val.1 v) →
      IsPhylogeneticNetwork T₂ → (∀ v, IsTreeNode T₂.val.1 v) →
        muDistance T₁ T₂ =
          (clusters T₁.val.1 T₁.val.2.2 ∆ clusters T₂.val.1 T₂.val.2.2).card) ∧
    (let IsTreeChildNetwork : (k : ℕ) → LeafLabelled k n → Prop := fun k N =>
        IsPhylogeneticNetwork N ∧
          (⟨N.val.1, N.val.2.1, fun i => if h : i - 1 < n then N.val.2.2 ⟨i - 1, h⟩
            else N.val.2.1⟩ : Network (Fin k)).IsTreeChild
      ∀ {m₁ m₂ m₃ : ℕ} (N₁ : LeafLabelled m₁ n) (N₂ : LeafLabelled m₂ n)
        (N₃ : LeafLabelled m₃ n), IsTreeChildNetwork m₁ N₁ → IsTreeChildNetwork m₂ N₂ →
        IsTreeChildNetwork m₃ N₃ →
      0 ≤ muDistance N₁ N₂ ∧
        (muDistance N₁ N₂ = 0 ↔
          ∃ h : m₁ = m₂, LeafLabelledIso (h ▸ N₁ : LeafLabelled m₂ n) N₂) ∧
        muDistance N₁ N₂ = muDistance N₂ N₁ ∧
        muDistance N₁ N₃ ≤ muDistance N₁ N₂ + muDistance N₂ N₃)

end WantedExt.Biology.MuDistanceMetricWanted
