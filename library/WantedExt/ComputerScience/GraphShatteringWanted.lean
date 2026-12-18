/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Graph shattering after a randomized pre-shattering phase

The shattering lemma of M. Fischer and M. Ghaffari (DISC 2017, arXiv:1705.04840v2, Lemma 2.3), with
(P1) stated for sets of vertices that are pairwise at distance at least $2c_2 + 1$ in $G$, and
with $c_3 < c_1 - 4c_2 - 3 - \log_\Delta 4$.

The graph is a `SimpleGraph` on a finite type `V`, with `n = Fintype.card V` vertices and maximum
degree `Δ = G.maxDegree`. Distances are `SimpleGraph.edist`, which is `⊤` between vertices in
different components. Vertex `v` draws its randomness from a probability space `(Ω v, μ v)`
independently of the other vertices, so the randomness of all vertices has the product law
`Measure.pi μ`. The random set is a function `B` of the randomness of all vertices, and each event
`{ω | v ∈ B ω}` is measurable. The locality condition, that whether `v ∈ B ω` holds is decided by
the coordinates `ω u` with `G.edist u v ≤ c₂`, is
`DependsOn (fun ω ↦ v ∈ B ω) {u | G.edist u v ≤ c₂}`. The
graph $H = G^{[2c_2+1,\, 4c_2+2]}$ is given by its adjacency relation. Logarithms to base `Δ` are
`Real.logb Δ`, the powers `Δ ^ (-c₁)` and `n ^ (-c₃)` are real powers, and the `O(·)` bound of
(P2) is a constant `C > 0` that depends only on `c₁`, `c₂` and `c₃`.
-/

namespace Cslib.Distributed.Shattering

open MeasureTheory

/-- **Graph shattering lemma.** Let $c_1 \ge 1$ and $c_3$ be real numbers and let $c_2 \ge 1$ be
an integer. There is a constant $C > 0$ such that the following holds. Let $G$ be a finite simple
graph with $n$ vertices and maximum degree $\Delta \ge 2$, and write $d(u, v)$ for the distance in
$G$, with $d(u, v) = \infty$ when $u$ and $v$ lie in different components. Each vertex $v$ draws
its randomness $\omega_v$ from a probability space $(\Omega_v, \mu_v)$, independently of the other
vertices, and $B = B(\omega)$ is a random set of vertices such that, for every vertex $v$, the event
$v \in B$ is measurable, has probability at most $\Delta^{-c_1}$, and depends only on the
$\omega_u$ with $d(u, v) \le c_2$. Let $H$ be the graph on the vertices of $G$ in which $u$ and $v$
are adjacent if and only if $2c_2 + 1 \le d(u, v) \le 4c_2 + 2$. If
$c_3 < c_1 - 4c_2 - 3 - \log_\Delta 4$, then with probability at least $1 - n^{-c_3}$ both of the
following hold:

* (P1) there is no set $U \subseteq B$ of vertices that are pairwise at distance at least
  $2c_2 + 1$ such that the subgraph $H[U]$ of $H$ induced by $U$ is connected and
  $|U| \ge \log_\Delta n$;
* (P2) every connected component of the subgraph $G[B]$ of $G$ induced by $B$ has at most
  $C \log_\Delta n \cdot \Delta^{2c_2}$ vertices.

Here $\log_\Delta$ is the real logarithm to base $\Delta$, and $\Delta^{-c_1}$ and $n^{-c_3}$ are
real powers.

Source:
- M. Fischer, M. Ghaffari, "Sublogarithmic Distributed Algorithms for Lovász Local Lemma, and the
  Complexity Hierarchy", DISC 2017, arXiv:1705.04840v2, Lemma 2.3 (The Shattering Lemma) and its
  proof in Appendix A.2. The lemma states (P1) for every connected component of $H[B]$, and the
  range $c_3 < c_1 - 4c_2 - 2$; the union bound of its proof, over the trees of $H$ whose
  vertices are pairwise at distance at least $2c_2 + 1$, gives (P1) and the range of $c_3$ as
  stated here. The hypotheses $c_1 \ge 1$ and $c_2 \ge 1$ are the source's; neither that union
  bound nor the greedy argument that gives (P2) uses them.
- L. Barenboim, M. Elkin, S. Pettie, J. Schneider, "The Locality of Distributed Symmetry
  Breaking", Journal of the ACM 63(3) (2016); FOCS 2012; numbering of arXiv:1202.1983v3:
  Lemma 3.3 (p. 17), about the set that the paper's own algorithm leaves, not an arbitrary
  random set.
- M. Ghaffari, "An Improved Distributed Algorithm for Maximal Independent Set", SODA 2016,
  arXiv:1506.05093v2, Lemmas 4.1 (p. 8) and 4.2 (p. 9), both about the set of vertices that the
  paper's own algorithm leaves undecided, not an arbitrary random set. -/
public theorem_wanted graph_shattering (c₁ : ℝ) (_hc₁ : 1 ≤ c₁) (c₂ : ℕ) (_hc₂ : 1 ≤ c₂) (c₃ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.maxDegree →
        ∀ (Ω : V → Type*) [∀ v, MeasurableSpace (Ω v)] (μ : ∀ v, Measure (Ω v))
          [∀ v, IsProbabilityMeasure (μ v)] (B : (∀ v, Ω v) → Set V),
          (∀ v, MeasurableSet {ω | v ∈ B ω}) →
          (∀ v, (Measure.pi μ).real {ω | v ∈ B ω} ≤ (G.maxDegree : ℝ) ^ (-c₁)) →
          (∀ v, DependsOn (fun ω ↦ v ∈ B ω) {u | G.edist u v ≤ c₂}) →
          ∀ H : SimpleGraph V, (∀ u v, H.Adj u v ↔
            ((2 * c₂ + 1 : ℕ) : ℕ∞) ≤ G.edist u v ∧ G.edist u v ≤ ((4 * c₂ + 2 : ℕ) : ℕ∞)) →
          c₃ < c₁ - 4 * c₂ - 3 - Real.logb G.maxDegree 4 →
          1 - (Fintype.card V : ℝ) ^ (-c₃) ≤ (Measure.pi μ).real {ω |
            (¬ ∃ U ⊆ B ω, U.Pairwise (fun u w ↦ ((2 * c₂ + 1 : ℕ) : ℕ∞) ≤ G.edist u w) ∧
              (H.induce U).Connected ∧ Real.logb G.maxDegree (Fintype.card V) ≤ U.ncard) ∧
            ∀ S : (G.induce (B ω)).ConnectedComponent,
              (S.supp.ncard : ℝ) ≤
                C * (Real.logb G.maxDegree (Fintype.card V) * (G.maxDegree : ℝ) ^ (2 * c₂))}

end Cslib.Distributed.Shattering
