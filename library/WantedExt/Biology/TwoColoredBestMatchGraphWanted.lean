/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph

/-!
# Support set of a two-coloured best match graph

The support leaves of the root of the least resolved tree of a two-coloured best match graph form
the graph's unique support set, and they exist exactly when the graph is connected. This module
states that target, for the definitions of
`Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph` and the best match graphs and least
resolved trees of `Domains.Biology.Phylogenetics.AhoTreeCharacterization`.

## Main results

* `WantedExt.Biology.TwoColoredBestMatchGraphWanted.isSupportSet_iff_eq_supportLeaves_root`: the
  target statement.

## References

* [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for two-colored best
  match graphs* (arXiv:2101.07000v1, Section 4, Lemma 8 and Theorem 4)][schaller2021leastresolved]
-/

@[expose] public section

namespace WantedExt.Biology.TwoColoredBestMatchGraphWanted

open Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph
open WantedExt.Biology.AhoTreeCharacterizationWanted (LeastResolved)

/-- **Support set of a two-coloured best match graph.** Let $L$ be a finite set of leaves, let
$\sigma : L \to \{0, 1\}$ be a colouring that uses both colours, and let $G$ be a digraph on $L$.
Let the hierarchy $H$ on $L$ be the least resolved tree of $(G, \sigma)$, given by its clusters:
the best match graph of $(H, \sigma)$ is $G$, and removing any cluster other than $L$ with at least
two leaves, which contracts an inner edge of the tree, changes the best match graph. Write $\rho$
for the root of this tree and $S_\rho$ for its support leaves, the children of $\rho$ that are
leaves. Then:

1. $S_\rho$ is the unique support set of $(G, \sigma)$: a set $A \subseteq L$ is a support set of
   $(G, \sigma)$ exactly when $A = S_\rho$;
2. $S_\rho$ is nonempty if and only if $G$ is connected, that is, the undirected graph on $L$ that
   joins $x \ne y$ whenever $x \to y$ or $y \to x$ is an arc of $G$ is connected.

Source claims: Every two-coloured digraph has exactly one support set, because the union of two
sets of umbrella vertices that contain the in-neighbours of their members again has this property
(Lemma 8). The source builds the support set from the sequence $S^{(0)} = U$ and
$S^{(k)} = \{x \in S^{(k-1)} : N^-(x) \subseteq S^{(k-1)}\}$, where $U$ is the set of umbrella
vertices and $N^-(x)$ the set of in-neighbours of $x$; the sequence decreases and is constant from
some $k < |L|$ on (equation (2)), and for a two-coloured best match graph the support set equals
$S^{(1)}$ (Lemma 9). The connected components of the digraph obtained from $G$ by deleting
$S_\rho$ are exactly the best match graphs of the subtrees below the children of $\rho$ that are
not leaves (Lemma 7), so each child of $\rho$ is either a support leaf or the root of the least
resolved tree of one of these components (Corollary 3).

Source: [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for
two-colored best match graphs* (arXiv:2101.07000v1, Section 4, Lemma 8 and
Theorem 4)][schaller2021leastresolved]. -/
public theorem_wanted isSupportSet_iff_eq_supportLeaves_root
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : Digraph α) (σ : α → Fin 2) (hσ : Function.Surjective σ)
    (H : Finset (Finset α)) (hH : LeastResolved H G σ) :
    (∀ A : Set α, IsSupportSet G σ A ↔ A = supportLeaves H Finset.univ) ∧
      ((supportLeaves H Finset.univ).Nonempty ↔ (SimpleGraph.fromRel G.Adj).Connected)

end WantedExt.Biology.TwoColoredBestMatchGraphWanted
