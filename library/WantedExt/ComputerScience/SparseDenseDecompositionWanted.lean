/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

/-!
# Sparse-dense decomposition of graphs of maximum degree `Δ`

For a finite simple graph of maximum degree `Δ` and a parameter `ε`, an edge is an `ε`-friend edge
when its endpoints have at least `(1 - ε) Δ` common neighbors, a vertex is `ε`-dense when at least
`(1 - ε) Δ` of its edges are `ε`-friend edges, and `ε`-sparse otherwise. The wanted statement
`SimpleGraph.sparseDenseDecomposition` bounds the number of edges in the neighborhood of an
`ε`-sparse vertex and partitions the vertices into sparse vertices and almost-cliques.

## References

* [D. G. Harris, J. Schneider and H.-H. Su, *Distributed (Δ+1)-Coloring in Sublogarithmic
  Rounds*, J. ACM 65(4) (2018)][harris2018distributed] (not read; unverified), and its
  extended arXiv version [arXiv:1603.01486v4 (§3)][harris2018distributedv4].
* [S. Assadi, Y. Chen and S. Khanna, *Sublinear Algorithms for (Δ + 1) Vertex Coloring*,
  SODA 2019][assadi2019sublinear] (not read; unverified), and its arXiv version
  [arXiv:1807.08886v2 (§2)][assadi2019sublinearv2].
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a finite simple graph $G$ with maximum degree $\Delta$ and a real number $\varepsilon$,
the pair $u, v$ is an *$\varepsilon$-friend edge* when $u$ and $v$ are adjacent and have at least
$(1 - \varepsilon)\Delta$ common neighbors: $|N(u) \cap N(v)| \ge (1 - \varepsilon)\Delta$, where
$N(x)$ is the set of neighbors of $x$ (which does not contain $x$). The relation is symmetric.

The sources take $\varepsilon \in [0, 1]$ (Harris, Schneider and Su) or $\varepsilon \in [0, 1)$
(Assadi, Chen and Khanna); allowing every real $\varepsilon$ is this definition's convention.

Source: [D. G. Harris, J. Schneider and H.-H. Su, *Distributed (Δ+1)-Coloring in Sublogarithmic
Rounds*, arXiv:1603.01486v4 (Definition 3.1, p. 5)][harris2018distributedv4], extended version of
the [STOC 2016 paper][harris2016distributed] (not read; unverified) and published as
[J. ACM 65(4) (2018)][harris2018distributed] (not read; unverified); [S. Assadi, Y. Chen and
S. Khanna, *Sublinear Algorithms for (Δ + 1) Vertex Coloring*, arXiv:1807.08886v2 (Definition 1,
p. 5)][assadi2019sublinearv2], published in [SODA 2019][assadi2019sublinear] (not read;
unverified). -/
def IsFriendEdge (ε : ℝ) (u v : V) : Prop :=
  G.Adj u v ∧
    (1 - ε) * (G.maxDegree : ℝ) ≤ ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ)

open Classical in
/-- For a finite simple graph $G$ with maximum degree $\Delta$ and a real number $\varepsilon$,
a vertex $v$ is *$\varepsilon$-dense* when at least $(1 - \varepsilon)\Delta$ of the edges at $v$
are $\varepsilon$-friend edges, that is, when at least $(1 - \varepsilon)\Delta$ vertices $u$ are
adjacent to $v$ and share at least $(1 - \varepsilon)\Delta$ neighbors with it. When
$\Delta = 0$, every vertex is $\varepsilon$-dense for every $\varepsilon$.

As for friend edges, allowing every real $\varepsilon$ is this definition's convention.

Source: [D. G. Harris, J. Schneider and H.-H. Su, *Distributed (Δ+1)-Coloring in Sublogarithmic
Rounds*, arXiv:1603.01486v4 (Definition 3.2, p. 6)][harris2018distributedv4], published as
[J. ACM 65(4) (2018)][harris2018distributed] (not read; unverified); [S. Assadi, Y. Chen and
S. Khanna, *Sublinear Algorithms for (Δ + 1) Vertex Coloring*, arXiv:1807.08886v2 (Definition 2,
p. 5)][assadi2019sublinearv2], published in [SODA 2019][assadi2019sublinear] (not read;
unverified). -/
def IsDenseVertex (ε : ℝ) (v : V) : Prop :=
  (1 - ε) * (G.maxDegree : ℝ) ≤ ((Finset.univ.filter fun u => G.IsFriendEdge ε v u).card : ℝ)

/-- For a finite simple graph $G$ with maximum degree $\Delta$ and a real number $\varepsilon$,
a vertex is *$\varepsilon$-sparse* when it is not $\varepsilon$-dense: fewer than
$(1 - \varepsilon)\Delta$ of the edges at it are $\varepsilon$-friend edges.

Source: [D. G. Harris, J. Schneider and H.-H. Su, *Distributed (Δ+1)-Coloring in Sublogarithmic
Rounds*, arXiv:1603.01486v4 (Definition 3.2, p. 6)][harris2018distributedv4], published as
[J. ACM 65(4) (2018)][harris2018distributed] (not read; unverified); [S. Assadi, Y. Chen and
S. Khanna, *Sublinear Algorithms for (Δ + 1) Vertex Coloring*, arXiv:1807.08886v2 (§2.1, after
Lemma 2.1, p. 5)][assadi2019sublinearv2], published in [SODA 2019][assadi2019sublinear] (not read;
unverified). -/
def IsSparseVertex (ε : ℝ) (v : V) : Prop :=
  ¬ G.IsDenseVertex ε v

open Classical in
/-- **Sparse-dense decomposition of graphs of maximum degree $\Delta$ into sparse vertices and
almost-cliques.** Let $G$ be a finite simple graph with maximum degree $\Delta$ (which is $0$ when
$G$ has no edges, in particular when it has no vertices), with $\varepsilon$-friend edges,
$\varepsilon$-dense and $\varepsilon$-sparse vertices as defined above.

1. For every $\varepsilon$ with $0 \le \varepsilon < 1$ and every $\varepsilon$-sparse vertex $v$,
   the number of edges of $G$ with both endpoints in the neighborhood $N(v)$ is at most
   $\binom{\Delta}{2} - \frac{1}{2}\varepsilon\Delta(\varepsilon\Delta - 1)$.
2. For every $\varepsilon$ with $0 \le \varepsilon < 1/10$, if $\Delta \ge 1$, then there are a
   set $V^{\mathrm{sparse}}_{\star}$ of vertices, a number $k \ge 0$ and sets $K_1, \dots, K_k$
   of vertices such that $V = V^{\mathrm{sparse}}_{\star} \sqcup K_1 \sqcup \dots \sqcup K_k$ (every
   vertex lies in one of these sets, and the sets are pairwise disjoint), every vertex of
   $V^{\mathrm{sparse}}_{\star}$ is $\varepsilon$-sparse, every $2\varepsilon$-sparse vertex lies
   in $V^{\mathrm{sparse}}_{\star}$, and every $K_i$ (an *almost-clique*) satisfies:
   - $(1 - \varepsilon)\Delta \le |K_i| \le (1 + 6\varepsilon)\Delta$;
   - every $v \in K_i$ has at most $7\varepsilon\Delta$ neighbors outside $K_i$:
     $|N(v) \setminus K_i| \le 7\varepsilon\Delta$;
   - every $v \in K_i$ has at most $6\varepsilon\Delta$ non-neighbors inside $K_i$, counted as
     $|K_i \setminus N(v)| \le 6\varepsilon\Delta$, so that $v$ itself is counted.

When $\Delta = 0$ no vertex is $\varepsilon$-sparse, so clause 1 holds trivially; clause 2 assumes
$\Delta \ge 1$. In clause 2 the family of almost-cliques may be empty.

Clause 2 is Lemma 2.3 of Assadi, Chen and Khanna (arXiv:1807.08886v2, p. 5), which states it
for every $\varepsilon \in [0, 1)$ and every graph; the hypotheses $\varepsilon < 1/10$ and
$\Delta \ge 1$ are this statement's. The count $|C_i \setminus N(v)|$ of the third item is the
one written in their Lemma 2.1. The proof of their Lemma 2.3 (p. 6) applies the decomposition of
Harris, Schneider and Su with parameter $2\varepsilon$. Harris, Schneider and Su prove, for a
parameter $\delta < 1/5$ only, the bound $|C_j \setminus N(v)| \le 3\delta\Delta$ (Definition 3.8
and Lemma 3.9) and the size bound $|C_j| \le (1 + 3\delta)\Delta$ (Corollary 3.10).

Clause 1 comes from the counting in the proof of Proposition 2.2 of Assadi, Chen and Khanna
(p. 5), which adds dummy vertices adjacent only to $v$ until $v$ has $\Delta$ neighbors and
counts the missing pairs. That proposition states the bound
$(1 - \varepsilon^2)\binom{\Delta}{2}$ instead, and the source does not prove the bound of clause 1.

Source: [S. Assadi, Y. Chen and S. Khanna, *Sublinear Algorithms for (Δ + 1) Vertex Coloring*,
arXiv:1807.08886v2 (§2.1, Proposition 2.2 and its proof, p. 5; §2.2, Lemma 2.3, p. 5, and its
proof, p. 6)][assadi2019sublinearv2], published in [SODA 2019][assadi2019sublinear] (not read;
unverified); [D. G. Harris, J. Schneider and H.-H. Su, *Distributed (Δ+1)-Coloring in
Sublogarithmic Rounds*, arXiv:1603.01486v4 (§3, Definition 3.8, Lemma 3.9 and Corollary 3.10,
p. 7)][harris2018distributedv4], extended version of the
[STOC 2016 paper][harris2016distributed] (not read; unverified) and published as
[J. ACM 65(4) (2018)][harris2018distributed] (not read; unverified). -/
theorem_wanted sparseDenseDecomposition :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ v : V, G.IsSparseVertex ε v →
      ((G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ G.neighborFinset v).card : ℝ) ≤
        ((G.maxDegree.choose 2 : ℕ) : ℝ) -
          ε * (G.maxDegree : ℝ) * (ε * (G.maxDegree : ℝ) - 1) / 2) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 / 10 → 1 ≤ G.maxDegree →
      ∃ (S : Finset V) (k : ℕ) (K : Fin k → Finset V),
        (∀ v : V, v ∈ S ∨ ∃ i, v ∈ K i) ∧
        (∀ i, Disjoint S (K i)) ∧
        Pairwise (fun i j => Disjoint (K i) (K j)) ∧
        (∀ v ∈ S, G.IsSparseVertex ε v) ∧
        (∀ v : V, G.IsSparseVertex (2 * ε) v → v ∈ S) ∧
        (∀ i, (1 - ε) * (G.maxDegree : ℝ) ≤ ((K i).card : ℝ) ∧
          ((K i).card : ℝ) ≤ (1 + 6 * ε) * (G.maxDegree : ℝ)) ∧
        (∀ i, ∀ v ∈ K i, ((G.neighborFinset v \ K i).card : ℝ) ≤ 7 * ε * (G.maxDegree : ℝ)) ∧
        (∀ i, ∀ v ∈ K i, ((K i \ G.neighborFinset v).card : ℝ) ≤ 6 * ε * (G.maxDegree : ℝ)))

end SimpleGraph
