/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph

/-!
# Trimming a nearly expanding set: wanted theorem

A nearly expanding set with few boundary edges contains a large set whose degree-preserving
induced subgraph is an expander and whose boundary at most doubles.

## Main statements

* `EndpointMapMultigraph.FiniteMultigraph.exists_trim_of_isNearlyExpanding`: the trimming lemma
  of Saranurak and Wang, its existence part.

Not stated here: the running time. The repository page cited below says the set is output by a
deterministic algorithm running in time $O(\delta_G(A) \log m / \varphi^2)$, where $m$ is the
number of edges. The repository has no encoding of multigraphs as word-RAM input, so the
running-time clause is not stated here; only the existence of the output set is.
-/

@[expose] public section

namespace EndpointMapMultigraph.FiniteMultigraph

/-- **A nearly expanding set contains a large degree-preserving φ/6-expander.** Let $G$ be a
finite undirected multigraph, let $\varphi \in (0, 1)$, and let $A$ be a set of vertices that is
nearly $\varphi$-expanding in $G$ with $\delta_G(A) \le \varphi \cdot \mathrm{vol}_G(A)/10$, where
$\delta_G$ counts the edges with exactly one endpoint in a set and $\mathrm{vol}_G$ sums degrees.
Then there is a set $A' \subseteq A$ such that

1. the degree-preserving induced subgraph $G\{A'\}$ has conductance $\Phi_{G\{A'\}} \ge \varphi/6$;
2. $\mathrm{vol}_G(A') \ge \mathrm{vol}_G(A) - 4\,\delta_G(A)/\varphi$;
3. $\delta_G(A') \le 2\,\delta_G(A)$.

The hypothesis $0 < \varphi \le 1$ is part of `IsNearlyExpanding`. The repository page cited below
also says that $A'$ is output by a deterministic algorithm running in time
$O(\delta_G(A) \log m / \varphi^2)$, where $m$ is the number of edges. The repository has no
encoding of multigraphs as word-RAM input, so that running-time clause is not stated here.

Source: as stated on the repository page `graph/roadmap/GraphTheory/graph-families-and-operations/`
`expansion-and-mixing/expander-decomposition-and-pruning/trimming-lemma.md`, which credits
[T. Saranurak and D. Wang, *Expander Decomposition and Pruning: Faster, Stronger, and
Simpler*][saranurak2019expander] (not read; unverified). -/
theorem_wanted exists_trim_of_isNearlyExpanding (G : FiniteMultigraph) {φ : ℝ} (hφ : φ < 1)
    {A : Finset G.Vertex} (hA : G.IsNearlyExpanding φ A)
    (hcut : (G.cutSize A : ℝ) ≤ φ * G.volume A / 10) :
    ∃ A' ⊆ A, φ / 6 ≤ (G.degreePreservingInduce A').conductance ∧
      G.volume A - 4 * (G.cutSize A : ℝ) / φ ≤ G.volume A' ∧ G.cutSize A' ≤ 2 * G.cutSize A

end EndpointMapMultigraph.FiniteMultigraph
