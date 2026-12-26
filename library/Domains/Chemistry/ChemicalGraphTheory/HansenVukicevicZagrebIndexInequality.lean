/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Basic.Real.Basic

import MathlibExt.Combinatorics.SimpleGraph.ZagrebIndexInequality

/-!
# Hansen–Vukičević Zagreb index inequality for chemical graphs

Bridges the generic simple-graph results in
`MathlibExt.Combinatorics.SimpleGraph.ZagrebIndexInequality` to the chemical-graph-theory API
in `Domains.Chemistry.ChemicalGraphTheory.GraphInvariants`:

* `zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four`: $M_1(G)/n \le M_2(G)/m$ when
  every vertex of $G$ has degree at most $4$ ($n \ge 1$, $m \ge 1$).
* `zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree`: equality for $d$-regular
  graphs (without requiring $d \le 4$).
* `zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite`: equality for
  semiregular bipartite graphs (without requiring $a, b \le 4$).
* `zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph`: exports $M_1 = 42$,
  $M_2 = 37$, $m = 8$, $\exists v,\, 4 < \deg(v)$ (proved via $\deg(0) = 5$), and $M_2/m < M_1/9$
  for $K_{1,5} \cup K_3$.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

private lemma zagrebFirstIndex_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    zagrebFirstIndex G = SimpleGraph.zagrebFirstIndex G :=
  rfl

private lemma zagrebSecondIndex_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    zagrebSecondIndex G = SimpleGraph.zagrebSecondIndex G :=
  (SimpleGraph.zagrebSecondIndex_eq_sum_lt G).symm

private lemma starK15UnionTriangleGraph_eq :
    starK15UnionTriangleGraph = SimpleGraph.starK15UnionTriangleGraph := by
  ext u v
  rfl

/-- **Hansen–Vukičević Zagreb index inequality for chemical graphs.** Let $G$ be a finite simple
graph on $n \ge 1$ vertices with $m \ge 1$ edges and vertex degrees $d_v$. If $G$ is a chemical
graph, that is $d_v \le 4$ for every vertex $v$, then

$$\frac{M_1(G)}{n} \le \frac{M_2(G)}{m},$$

as real numbers, where $M_1 = \sum_v d_v^2$ and $M_2 = \sum_{uv \in E(G)} d_u d_v$. The
statement allows isolated vertices and several connected components.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
the inequality $M_1(G)/n \le M_2(G)/m$ for all chemical graphs, crediting P. Hansen and
D. Vukičević (2007); S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica
Acta 84(1) (2011) 17–19, https://doi.org/10.5562/cca1579 (p. 17), whose Conjecture 1,
equation (1) prints the denominators swapped ($M_1/m \le M_2/n$, for connected graphs) while its
later equations and counterexample use the intended normalization $M_1/n \le M_2/m$ and report
the chemical-graph case proved. The statement above, like Liu and You's, has no connectivity
hypothesis. -/
public theorem zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card)
    (hchem : ∀ v : Fin n, G.degree v ≤ 4) :
    (zagrebFirstIndex G : ℝ) / n ≤ (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  simpa only [zagrebFirstIndex_eq, zagrebSecondIndex_eq, Fintype.card_fin] using
    SimpleGraph.zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four
      G (by simpa using hn) hm hchem

/-- **Equality for regular graphs.** If a finite simple graph $G$ on $n \ge 1$ vertices with
$m \ge 1$ edges is $d$-regular, then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $d$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case $d > 4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ G.edgeFinset.card) (hreg : G.IsRegularOfDegree d) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  simpa only [zagrebFirstIndex_eq, zagrebSecondIndex_eq, Fintype.card_fin] using
    SimpleGraph.zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree
      G d (by simpa using hn) hm hreg

/-- **Equality for semiregular bipartite graphs.** Let $G$ be a finite simple graph on $n \ge 1$
vertices with $m \ge 1$ edges whose vertices split into a set $A$ of vertices of degree $a$ and
its complement, of vertices of degree $b$, such that every edge joins a vertex of $A$ to a
vertex outside $A$. Then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $a$ or $b$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case of degrees above
$4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ) (A : Set (Fin n))
    (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card) (hA : ∀ v ∈ A, G.degree v = a)
    (hB : ∀ v ∉ A, G.degree v = b)
    (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  simpa only [zagrebFirstIndex_eq, zagrebSecondIndex_eq, Fintype.card_fin] using
    SimpleGraph.zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
      G a b A (by simpa using hn) hm hA hB hbip

/-- **The inequality is not valid for all graphs.** For the disjoint union $K_{1,5} \cup K_3$
of the star $K_{1,5}$ and the triangle $K_3$, with $n = 9$ vertices, $m = 8$ edges, $M_1 = 42$
and $M_2 = 37$, one has

$$\frac{M_2}{m} = \frac{37}{8} < \frac{14}{3} = \frac{M_1}{n}.$$

The theorem computes $M_1 = 42$, $M_2 = 37$ and $m = 8$, exports the existential bound
$\exists v : \mathrm{Fin}\,9,\, 4 < \deg(v)$ (proved via the calculation $\deg(0) = 5$), and
deduces $M_2/m < M_1/9$.

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18), which attributes $K_{1,5} \cup K_3$ as
the smallest counterexample to P. Hansen and D. Vukičević (minimality is not proved here);
B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in Mathematical
and in Computer Chemistry 65 (2011) 581–593 (p. 583). -/
public theorem zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph :
    zagrebFirstIndex starK15UnionTriangleGraph = 42 ∧
      zagrebSecondIndex starK15UnionTriangleGraph = 37 ∧
      starK15UnionTriangleGraph.edgeFinset.card = 8 ∧
      (∃ v : Fin 9, 4 < starK15UnionTriangleGraph.degree v) ∧
      (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
          starK15UnionTriangleGraph.edgeFinset.card <
        (zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9 := by
  have hbase := SimpleGraph.zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph
  have hbridge : ∀ (G₁ G₂ : SimpleGraph (Fin 9)) [d₁ : DecidableRel G₁.Adj]
      [d₂ : DecidableRel G₂.Adj], G₁ = G₂ →
      G₁.zagrebFirstIndex = G₂.zagrebFirstIndex ∧
      G₁.zagrebSecondIndex = G₂.zagrebSecondIndex ∧
      G₁.edgeFinset.card = G₂.edgeFinset.card ∧
      ((∃ v : Fin 9, 4 < G₁.degree v) ↔ ∃ v : Fin 9, 4 < G₂.degree v) := by
    rintro G _ d₁ d₂ rfl
    cases Subsingleton.elim d₁ d₂
    exact ⟨rfl, rfl, rfl, Iff.rfl⟩
  rcases hbridge starK15UnionTriangleGraph SimpleGraph.starK15UnionTriangleGraph
    starK15UnionTriangleGraph_eq with ⟨h1, h2, h3, h4⟩
  simp_rw [zagrebFirstIndex_eq, zagrebSecondIndex_eq, h1, h2, h3, h4]
  exact hbase

end WantedExt.Chemistry.ChemicalGraphTheory
