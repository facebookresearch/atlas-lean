/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Property testing in the dense graph model

A graph on the vertex set $\{0, \dots, n - 1\}$ is accessed through an adjacency oracle that
answers, for an unordered pair $\{u, v\}$, whether it is an edge. This file defines graph
properties, the edit distance between two graphs on the same vertex set, $\varepsilon$-farness
from a property, one-sided testers that make at most $q$ queries, and testability with a query
bound that depends only on $\varepsilon$.

A randomized oracle algorithm is a probability distribution (`PMF`) on deterministic adaptive
query trees, the decision trees `StatMech.OSSS.DecisionTree` over the unordered pairs of
vertices; it makes at most $q$ queries when every tree it can pick has depth at most $q$.

## Main definitions

* `Cslib.PropertyTesting.DenseGraph.GraphProperty`: a set of graphs on $\{0, \dots, n - 1\}$
  for each $n$, closed under isomorphism.
* `Cslib.PropertyTesting.DenseGraph.editDist`: the number of unordered pairs on which two graphs
  on the same vertex set differ.
* `Cslib.PropertyTesting.DenseGraph.IsFar`: $G$ is $\varepsilon$-far from a property.
* `Cslib.PropertyTesting.DenseGraph.adjOracle`: the answers of the adjacency oracle of $G$.
* `Cslib.PropertyTesting.DenseGraph.IsOneSidedTester`: a one-sided tester with proximity
  $\varepsilon$ and query complexity $q$.
* `Cslib.PropertyTesting.DenseGraph.IsTestable`: a property is testable.

## References

* [O. Goldreich, S. Goldwasser and D. Ron, *Property Testing and Its Connection to Learning and
  Approximation*][goldreich1998propertytesting] (not read; unverified).
* [O. Goldreich, *Introduction to Property Testing*
  (Chapter 8, §8.2.1)][goldreich2017propertytesting] (not read; unverified).
-/

@[expose] public section

namespace Cslib.PropertyTesting.DenseGraph

open StatMech.OSSS

/-- A **graph property** in the dense graph model: for every $n \in \mathbb{N}$ a set
$\Pi_n$ of simple graphs on the vertex set $\{0, \dots, n - 1\}$, closed under isomorphism: if
$G \in \Pi_n$ and $H$ is a graph on the same vertex set isomorphic to $G$, then $H \in \Pi_n$.
Isomorphic finite graphs have the same number of vertices, so this is closure under isomorphism
of the whole family. Each $\Pi_n$ may be empty; for $n = 0$ the only graph is the empty graph.

Source: [O. Goldreich, S. Goldwasser and D. Ron, *Property Testing and Its Connection to
Learning and Approximation*, J. ACM 45(4), 1998, pp. 653–750][goldreich1998propertytesting]
(not read; unverified) and [O. Goldreich, *Introduction to Property Testing* (Chapter 8,
§8.2.1)][goldreich2017propertytesting] (not read; unverified), both credited for property
testing in the dense graph model. -/
structure GraphProperty where
  /-- The graphs of the property on the vertex set $\{0, \dots, n - 1\}$. -/
  graphs : (n : ℕ) → Set (SimpleGraph (Fin n))
  /-- The property is closed under isomorphism. -/
  iso_mem : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) → G ∈ graphs n →
    H ∈ graphs n

/-- The **edit distance** of two simple graphs $G$ and $H$ on the vertex set
$\{0, \dots, n - 1\}$: the number of unordered pairs $\{u, v\}$ of distinct vertices that are an
edge of exactly one of the two graphs, that is, the size of the symmetric difference of their
edge sets. It is the number of edge insertions and deletions that turn $G$ into $H$; counting
ordered pairs $(u, v)$, the entries of the adjacency matrices, would double it. It is $0$ when
$G = H$. -/
noncomputable def editDist {n : ℕ} (G H : SimpleGraph (Fin n)) : ℕ :=
  (symmDiff G.edgeSet H.edgeSet).ncard

/-- A simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$ is **$\varepsilon$-far** from a
graph property $\Pi$ when every graph $H \in \Pi_n$ differs from $G$ in strictly more than
$\varepsilon n^2$ unordered vertex pairs: $\varepsilon n^2 < \operatorname{dist}(G, H)$ for
the edit distance $\operatorname{dist}$ (the number of edge insertions and deletions turning
$G$ into $H$); edit distance exactly $\varepsilon n^2$ is not enough. Here $\varepsilon$ is
any real number.

Degenerate cases: when $\Pi_n$ is empty, every graph on $n$ vertices is $\varepsilon$-far
from $\Pi$; for $n = 0$, the empty graph is $\varepsilon$-far from $\Pi$ exactly when $\Pi_0$
is empty; for $\varepsilon < 0$ and $n \ge 1$, every graph on $n$ vertices is
$\varepsilon$-far from $\Pi$.

Source: [O. Goldreich, S. Goldwasser and D. Ron, *Property Testing and Its Connection to
Learning and Approximation*, J. ACM 45(4), 1998, pp. 653–750][goldreich1998propertytesting]
(not read; unverified) and [O. Goldreich, *Introduction to Property Testing* (Chapter 8,
§8.2.1)][goldreich2017propertytesting] (not read; unverified), both credited for the notion
of $\varepsilon$-far graphs in the dense graph model. Counting unordered pairs is this
definition's convention. -/
def IsFar (P : GraphProperty) (ε : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ H ∈ P.graphs n, ε * (n : ℝ) ^ 2 < (editDist G H : ℝ)

/-- The **adjacency oracle** of a simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$, as
a Boolean function on unordered pairs of vertices: it answers `true` on $\{u, v\}$ exactly when
$\{u, v\}$ is an edge of $G$. A pair $\{u, u\}$ is never an edge, so the answer there is
`false`. -/
noncomputable def adjOracle {n : ℕ} (G : SimpleGraph (Fin n)) : Sym2 (Fin n) → Bool :=
  fun e => by classical exact decide (e ∈ G.edgeSet)

/-- A **one-sided tester** for a graph property $\Pi$ on $n$ vertices, with proximity parameter
$\varepsilon$ and query complexity $q$. The randomized oracle algorithm is a probability
distribution $T$ on deterministic adaptive query trees: each internal node queries the adjacency
oracle on an unordered pair $\{u, v\}$ of vertices ($u = v$ allowed, answered "no"), continues
in its first subtree on "yes" and in its second on "no", and each leaf outputs `true`
(accept) or `false` (reject). The conditions are:

* every tree in the support of $T$ has depth at most $q$, so every run makes at most $q$
  queries (repeated queries counted);
* every $G \in \Pi_n$ is accepted with probability $1$;
* every $G$ on $n$ vertices that is $\varepsilon$-far from $\Pi$ is rejected with probability
  at least $2/3$.

Degenerate cases: for $q = 0$ every tree in the support is a leaf, so the algorithm makes no
query; when $\Pi_n$ is empty, every graph on $n$ vertices is $\varepsilon$-far from $\Pi$ and
must be rejected with probability at least $2/3$.

Source: [O. Goldreich, S. Goldwasser and D. Ron, *Property Testing and Its Connection to
Learning and Approximation*, J. ACM 45(4), 1998, pp. 653–750][goldreich1998propertytesting]
(not read; unverified) and [O. Goldreich, *Introduction to Property Testing* (Chapter 8,
§8.2.1)][goldreich2017propertytesting] (not read; unverified), both credited for testers in the
dense graph model. Modelling the algorithm as a distribution on query trees, with no bound on
its running time, is this definition's convention. -/
structure IsOneSidedTester (P : GraphProperty) (n : ℕ) (ε : ℝ) (q : ℕ)
    (T : PMF (DecisionTree (Sym2 (Fin n)))) : Prop where
  /-- Every tree the algorithm can pick makes at most `q` queries. -/
  depth_le : ∀ t ∈ T.support, t.depth ≤ q
  /-- Every graph of the property is accepted with probability `1`. -/
  accept : ∀ G ∈ P.graphs n, T.toOuterMeasure {t | t.eval (adjOracle G) = true} = 1
  /-- Every `ε`-far graph is rejected with probability at least `2 / 3`. -/
  reject : ∀ G : SimpleGraph (Fin n), IsFar P ε G →
    2 / 3 ≤ T.toOuterMeasure {t | t.eval (adjOracle G) = false}

/-- A graph property $\Pi$ is **testable** in the dense graph model when its query complexity
depends only on the proximity parameter: for every $\varepsilon > 0$ there is $q \in \mathbb{N}$
such that for every number of vertices $n$ there is a one-sided tester for $\Pi$ on $n$ vertices
with proximity $\varepsilon$ and query complexity $q$. The tester may depend on $n$ and
$\varepsilon$, while $q$ may not depend on $n$.

Source: [O. Goldreich, S. Goldwasser and D. Ron, *Property Testing and Its Connection to
Learning and Approximation*, J. ACM 45(4), 1998, pp. 653–750][goldreich1998propertytesting]
(not read; unverified) and [O. Goldreich, *Introduction to Property Testing* (Chapter 8,
§8.2.1)][goldreich2017propertytesting] (not read; unverified), both credited for testability
in the dense graph model. Requiring one-sided testers, quantifying over every
$\varepsilon > 0$ and allowing a separate tester for each $n$ are this definition's
conventions. -/
def IsTestable (P : GraphProperty) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ n : ℕ, ∃ T : PMF (DecisionTree (Sym2 (Fin n))),
    IsOneSidedTester P n ε q T

end Cslib.PropertyTesting.DenseGraph
