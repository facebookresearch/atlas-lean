/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ClusteringSystems

/-!
# Regular and cluster networks of a clustering system

A statement-only request: the characterizations of regular networks and of cluster networks, the
unique cluster network of a clustering system, obtained from its Hasse diagram by expanding every
hybrid vertex, and the least common ancestors in it when the clustering system is closed, as
[Hellmuth, Schaller and Stadler][hellmuth2022clustering] prove them. The Hasse diagram of a
clustering system is its unique regular network, and the closed clustering systems are those of
lca-networks:
`Domains.Biology.Phylogenetics.ClusteringSystems.hasse_isRegularNetwork_and_unique` and
`Domains.Biology.Phylogenetics.ClusteringSystems.isIntersectionClosed_iff_exists_isLcaNetwork`.

## References

* [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
  networks*][hellmuth2022clustering]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.ClusteringSystemsWanted

open Domains.Biology.Phylogenetics.ClusteringSystems
open Digraph.SecondNeighborhood (outDegree)

universe u v

open Classical in
/-- **Unique regular and cluster networks of a clustering system.** Let $X$ be a finite set of
taxa.

1. A network on $X$ is regular if and only if it is semi-regular and has no vertex with exactly
   one child; equivalently, if and only if it is least-resolved and satisfies (PCC).
2. A network on $X$ is a cluster network if and only if it is semi-regular, separated and
   phylogenetic.
3. For every clustering system $\mathscr C$ on $X$, the network obtained from the Hasse diagram
   $\mathscr H[\mathscr C]$ by expanding every hybrid vertex $w$ (adding a new vertex $w'$,
   redirecting every arc into $w$ to $w'$ and adding the arc $(w', w)$) is a cluster network on
   $X$ with clustering system $\mathscr C$, the vertex of each taxon $x$ being $\{x\}$, and
   every cluster network on $X$ with clustering system $\mathscr C$ is isomorphic to it by an
   isomorphism that maps the vertex of each taxon $x$ to $\{x\}$.
4. If $\mathscr C$ is moreover closed, that cluster network is an lca-network: every nonempty set
   of taxa has exactly one least common ancestor in it.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Theorem 4.8, p. 19; Theorems 4.17 and 4.19, p. 21; Theorem 4.25, p. 24;
Proposition 6.21, p. 31)][hellmuth2022clustering]. -/
public theorem_wanted regular_and_cluster_networks {X : Type u} [Fintype X] [DecidableEq X] :
    (∀ {W : Type v} [Fintype W] (G : Digraph W) [DecidableRel G.Adj] (lab : X → W),
      IsNetwork G lab →
        ((IsRegularNetwork G lab ↔ IsSemiRegular G lab ∧ ∀ w, outDegree G w ≠ 1) ∧
          (IsRegularNetwork G lab ↔ IsLeastResolved G lab ∧ PathClusterComparable G lab)) ∧
        (IsClusterNetwork G lab ↔ IsSemiRegular G lab ∧ IsSeparated G ∧ IsPhylogenetic G)) ∧
    ∀ {𝒞 : Finset (Finset X)} (h : IsClusteringSystem 𝒞),
      (IsNetwork (expandHybrids (hasse 𝒞)) (Sum.inl ∘ hasseLeaf h) ∧
        IsClusterNetwork (expandHybrids (hasse 𝒞)) (Sum.inl ∘ hasseLeaf h) ∧
        clusters (expandHybrids (hasse 𝒞)) (Sum.inl ∘ hasseLeaf h) = 𝒞) ∧
      (∀ {W : Type v} [Fintype W] (G : Digraph W) [DecidableRel G.Adj] (lab : X → W),
        IsNetwork G lab → IsClusterNetwork G lab → clusters G lab = 𝒞 →
          ∃ e : W ≃ (𝒞 ⊕ {C : 𝒞 // IsHybrid (hasse 𝒞) C}),
            (∀ a b, G.Adj a b ↔ (expandHybrids (hasse 𝒞)).Adj (e a) (e b)) ∧
              ∀ x, e (lab x) = Sum.inl (hasseLeaf h x)) ∧
      (IsIntersectionClosed 𝒞 →
        IsLcaNetwork (expandHybrids (hasse 𝒞)) (Sum.inl ∘ hasseLeaf h))

end WantedExt.Biology.Phylogenetics.ClusteringSystemsWanted
