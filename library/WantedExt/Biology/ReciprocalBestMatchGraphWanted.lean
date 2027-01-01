/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph

/-!
# Connected components of a reciprocal best match graph

For a surjective colouring with at least two colours, a coloured graph is a reciprocal best match
graph exactly when each of its connected components is one and some component carries every
colour; a tree explaining the whole graph explains each component after restriction to the
component's leaves. This module states that target, for the
definitions of `Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph`.

## Main results

* `WantedExt.Biology.ReciprocalBestMatchGraphWanted.isReciprocalBestMatchGraph_iff_components`:
  the target statement.

## References

* [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
  Section 5, Theorems 2 and 3)][geiss2019reciprocal]
-/

@[expose] public section

namespace WantedExt.Biology.ReciprocalBestMatchGraphWanted

open Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph

open Classical in
/-- **Connected components of a reciprocal best match graph.** Let $L$ be a finite set of leaves,
let $S$ be a set of at least two colours, let $\sigma : L \to S$ be a surjective colouring, so that
every colour of $S$ is used, and let $G$ be an undirected graph on $L$. For a connected component
of $G$ with vertex set $L^*$, write $G[L^*]$ for the subgraph of $G$ induced on $L^*$ and
$\sigma|_{L^*}$ for the restriction of $\sigma$ to $L^*$.

1. $(G, \sigma)$ is a reciprocal best match graph if and only if $(G[L^*], \sigma|_{L^*})$ is a
   reciprocal best match graph for the vertex set $L^*$ of every connected component, and the
   vertex set of at least one connected component contains leaves of every colour of $S$.
2. If a hierarchy $H$ on $L$, the clusters of a rooted phylogenetic tree $T$ with leaf set $L$,
   explains $(G, \sigma)$, then for the vertex set $L^*$ of every connected component, the
   restriction of $H$ to $L^*$, the clusters of the restricted tree $T|_{L^*}$, explains
   $(G[L^*], \sigma|_{L^*})$; in particular that component is a reciprocal best match graph.

Source: [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
Section 5, Theorems 2 and 3)][geiss2019reciprocal]. -/
public theorem_wanted isReciprocalBestMatchGraph_iff_components
    {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} [Nontrivial S]
    (G : SimpleGraph α) (σ : α → S) (hσ : Function.Surjective σ) :
    (IsReciprocalBestMatchGraph G σ ↔
      (∀ c : G.ConnectedComponent,
        IsReciprocalBestMatchGraph (G.induce c.supp) fun v : c.supp => σ v) ∧
      ∃ c : G.ConnectedComponent, ∀ s : S, ∃ v ∈ c.supp, σ v = s) ∧
    ∀ H : Finset (Finset α), ExplainsReciprocal H G σ → ∀ c : G.ConnectedComponent,
      ExplainsReciprocal (restrictToLeaves H c.supp) (G.induce c.supp) fun v : c.supp => σ v

end WantedExt.Biology.ReciprocalBestMatchGraphWanted
