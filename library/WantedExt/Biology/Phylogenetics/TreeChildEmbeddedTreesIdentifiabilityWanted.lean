/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability

/-!
# Embedded spanning trees of tree-child networks and identifiability

Francis and Moulton show that a tree-child network $N$ is determined, up to isomorphism, by its
set $S(N)$ of embedded spanning trees. For the recombination–mutation model $RM(\mu, p)$ over an
alphabet of at least two letters, the statements here say that, for long enough alignments and a
small enough switching probability $p$, equal alignment distributions force equal sets of
embedded spanning trees, and that tree-child networks on $X$ with a fixed number of
reticulations and no arc from the root to a reticulation are identifiable; the source states
these results for alphabets of any size.

With one letter there is a single alignment of each length, and the rooted trees $((a, b), c)$
and $((a, c), b)$ on three taxa, which have different embedded spanning trees, give it the same
weight at every length
(`DomainsTest.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability`).

The networks, the embedded spanning trees and the models are
`Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability`, which also proves that a
tree-child network has $2^{r(N)}$ pairwise non-isomorphic embedded spanning trees, that
isomorphic networks have the same embedded spanning trees, and the characterization of
tree-child networks whose embedded spanning trees are all $X$-trees.

## References

* [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
  probabilistic recombination-mutation model of evolution*][francis2017identifiability]:
  Theorem 3.5, Theorem 6.1, and Corollaries 6.2 and 6.3.
-/

public section

namespace WantedExt.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiabilityWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability

/-! ### Embedded spanning trees of tree-child networks -/

/-- **Tree-child networks are determined by their embedded spanning trees.** Let $G$ and $G'$ be
tree-child binary phylogenetic networks with leaves labelled by the same set $X$. Then $G$ and
$G'$ have the same embedded spanning trees, $S(G) = S(G')$, if and only if they are isomorphic
by an isomorphism of directed graphs fixing $X$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Theorem 3.5)][francis2017identifiability]. -/
theorem_wanted sameEmbeddedSpanningTrees_iff_networkIso {X V W : Type*} [Finite V] [Finite W]
    {G : Digraph V} {ρ : V} {ι : X → V} {G' : Digraph W} {ρ' : W} {ι' : X → W}
    (hN : IsNetworkOn G ρ ι) (hN' : IsNetworkOn G' ρ' ι') (htc : IsTreeChild G ρ)
    (htc' : IsTreeChild G' ρ') :
    SameEmbeddedSpanningTrees G ι G' ι' ↔ NetworkIso G ι G' ι'

/-! ### Identifiability under the recombination–mutation model -/

/-- **Long alignments detect each embedded spanning tree.** Let $\Sigma$ be a finite alphabet with
at least two letters and $\mu \in (0, 1/|\Sigma|)$. Let $G$ and $G'$ be binary phylogenetic
networks with leaves labelled by the same set $X$, both with $\omega$ reticulations, whose
embedded spanning trees are all $X$-trees, with $|S(G)| = |S(G')| = 2^\omega$. Then for every
arc choice $R$ of $G$ there are a length $L \ge 1$ and a switching probability $p \in (0, 1)$
such that, if $G$ and $G'$ give every alignment of length $L$ the same weight under the model
$RM(\mu, p)$, the undirected tree $T_R$ is an embedded spanning tree of $G'$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Theorem 6.1)][francis2017identifiability], which is stated there with no bound on the size of
the alphabet. -/
theorem_wanted isEmbeddedSpanningTree_of_alignmentLaw_eq {X V W α : Type*} [Fintype V]
    [Fintype W] [Fintype α] (hα : 2 ≤ Fintype.card α) {G : Digraph V} {ρ : V} {ι : X → V}
    {G' : Digraph W} {ρ' : W} {ι' : X → W} (hN : IsNetworkOn G ρ ι) (hN' : IsNetworkOn G' ρ' ι')
    {ω : ℕ} (hω : reticulationCount G = ω) (hω' : reticulationCount G' = ω)
    (hX : ∀ c : ArcChoice G, IsXTree (spanningTree G c).toSimpleGraphInclusive ι)
    (hX' : ∀ c' : ArcChoice G', IsXTree (spanningTree G' c').toSimpleGraphInclusive ι')
    (hS : embeddedSpanningTreeCount G ι = 2 ^ ω) (hS' : embeddedSpanningTreeCount G' ι' = 2 ^ ω)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 (1 / (Fintype.card α : ℝ))) (c : ArcChoice G) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      (∀ A : Fin L → X → α, alignmentLaw G ι μ p L A = alignmentLaw G' ι' μ p L A) →
        IsEmbeddedSpanningTree G' ι' (spanningTree G c).toSimpleGraphInclusive ι

/-- **Long alignments detect the set of embedded spanning trees.** Let $\Sigma$ be a finite
alphabet with at least two letters and $\mu \in (0, 1/|\Sigma|)$. Let $G$ and $G'$ be binary
phylogenetic networks with leaves labelled by the same set $X$, both with $\omega$
reticulations, whose embedded spanning trees are all $X$-trees, with
$|S(G)| = |S(G')| = 2^\omega$. Then there are a length $L \ge 1$ and a switching probability
$p \in (0, 1)$ such that, if $G$ and $G'$ give every alignment of length $L$ the same weight
under the model $RM(\mu, p)$, then $S(G) = S(G')$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Corollary 6.2)][francis2017identifiability], which is stated there with no bound on the size
of the alphabet. -/
theorem_wanted sameEmbeddedSpanningTrees_of_alignmentLaw_eq {X V W α : Type*} [Fintype V]
    [Fintype W] [Fintype α] (hα : 2 ≤ Fintype.card α) {G : Digraph V} {ρ : V} {ι : X → V}
    {G' : Digraph W} {ρ' : W} {ι' : X → W} (hN : IsNetworkOn G ρ ι) (hN' : IsNetworkOn G' ρ' ι')
    {ω : ℕ} (hω : reticulationCount G = ω) (hω' : reticulationCount G' = ω)
    (hX : ∀ c : ArcChoice G, IsXTree (spanningTree G c).toSimpleGraphInclusive ι)
    (hX' : ∀ c' : ArcChoice G', IsXTree (spanningTree G' c').toSimpleGraphInclusive ι')
    (hS : embeddedSpanningTreeCount G ι = 2 ^ ω) (hS' : embeddedSpanningTreeCount G' ι' = 2 ^ ω)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 (1 / (Fintype.card α : ℝ))) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      (∀ A : Fin L → X → α, alignmentLaw G ι μ p L A = alignmentLaw G' ι' μ p L A) →
        SameEmbeddedSpanningTrees G ι G' ι'

/-- **Identifiability of tree-child networks.** Let $\Sigma$ be a finite alphabet with at least
two letters and $\mu \in (0, 1/|\Sigma|)$. Let $G$ and $G'$ be tree-child binary phylogenetic
networks with leaves labelled by the same set $X$, with the same number of reticulations, in
which no arc joins the root to a reticulation. If $G$ and $G'$ are not isomorphic by an
isomorphism fixing $X$, then there are a length $L \ge 1$, a switching probability
$p \in (0, 1)$ and an alignment of length $L$ to which $G$ and $G'$ give different weights
under the model $RM(\mu, p)$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Corollary 6.3)][francis2017identifiability], which is stated there with no bound on the size
of the alphabet. -/
theorem_wanted exists_alignmentLaw_ne_of_not_networkIso {X V W α : Type*} [Fintype V]
    [Fintype W] [Fintype α] (hα : 2 ≤ Fintype.card α) {G : Digraph V} {ρ : V} {ι : X → V}
    {G' : Digraph W} {ρ' : W} {ι' : X → W} (hN : IsNetworkOn G ρ ι) (hN' : IsNetworkOn G' ρ' ι')
    (htc : IsTreeChild G ρ) (htc' : IsTreeChild G' ρ')
    (hroot : ∀ v, G.Adj ρ v → ¬ IsReticulation G v)
    (hroot' : ∀ v, G'.Adj ρ' v → ¬ IsReticulation G' v)
    (hr : reticulationCount G = reticulationCount G')
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 (1 / (Fintype.card α : ℝ))) (hiso : ¬ NetworkIso G ι G' ι') :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1, ∃ A : Fin L → X → α,
      alignmentLaw G ι μ p L A ≠ alignmentLaw G' ι' μ p L A

end WantedExt.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiabilityWanted
