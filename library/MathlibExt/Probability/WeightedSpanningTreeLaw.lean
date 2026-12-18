/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Combinatorics.EndpointMapMultigraph.SpanningTree

/-!
# Weighted spanning trees of finite networks

A finite network is a multigraph given by endpoint maps `end₁ end₂ : E → V` with finitely many
edges (see `MathlibExt.Combinatorics.EndpointMapMultigraph`), connected in the sense that
`(EndpointMapMultigraph.underlyingGraph end₁ end₂).Connected`, together with conductances
`c : E → ℝ` with `∀ e, 0 < c e`: the edge weights that `EndpointMapMultigraph.effectiveResistance`
takes, here positive. Every element of `E` is an edge of its own, so parallel edges and loops keep
their identities, and spanning trees (`EndpointMapMultigraph.spanningTrees`) are sets of these
edges.

`EndpointMapMultigraph.weightedSpanningTreeLaw` is the law on the spanning trees under which a
spanning tree `t` has the probability `∏ e ∈ t, c e` divided by the sum of these products over all
spanning trees. That normalizer is positive
(`EndpointMapMultigraph.sum_prod_spanningTrees_pos`) because a connected multigraph has a
spanning tree (`EndpointMapMultigraph.exists_isSpanningTree`), so the probabilities sum to one
(`EndpointMapMultigraph.sum_ofReal_prod_div_eq_one`).

## Implementation notes

The vertex type is not assumed finite: a connected multigraph with finitely many edges has
finitely many vertices.

## References

* [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*
  (authors' version of 27 January 2009, §1, p. 4, §2, pp. 5–6, and §3, p. 7)][benjamini2009forests]
-/

@[expose] public section

namespace EndpointMapMultigraph

variable {V E : Type*}

/-- **The weighted sum over spanning trees is positive.** Let $V$ be a set, let $E$ be a finite
set and let $\mathrm{end}_1, \mathrm{end}_2 \colon E \to V$ be maps, read as the undirected
multigraph on $V$ whose edges are the elements of $E$, the edge $e$ joining $\mathrm{end}_1(e)$
and $\mathrm{end}_2(e)$. Assume that it is connected: $V$ is nonempty, and any two vertices are
joined by a walk along its edges. Let $c \colon E \to \mathbb{R}$ satisfy $c(e) > 0$ for every
$e \in E$. Then

$$\sum_{t} \prod_{e \in t} c(e) > 0,$$

where $t$ runs over the spanning trees of the multigraph: the sets $t \subseteq E$ such that the
simple graph on $V$ in which two distinct vertices are adjacent exactly when some edge of $t$
joins them is a tree, no $e \in t$ has $\mathrm{end}_1(e) = \mathrm{end}_2(e)$, and no two
distinct edges of $t$ have the same unordered pair of endpoints.

Source: derived here, after [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning
forests* (authors' version of 27 January 2009, §3, p. 7)][benjamini2009forests]. -/
theorem sum_prod_spanningTrees_pos [Fintype E] {end₁ end₂ : E → V}
    (hconn : (underlyingGraph end₁ end₂).Connected) {c : E → ℝ} (hc : ∀ e, 0 < c e) :
    0 < ∑ t ∈ spanningTrees end₁ end₂, ∏ e ∈ t, c e := by
  obtain ⟨t, ht⟩ := exists_isSpanningTree hconn
  exact Finset.sum_pos (fun t _ => Finset.prod_pos fun e _ => hc e) ⟨t, mem_spanningTrees.2 ht⟩

/-- **The weighted spanning-tree probabilities sum to one.** Let $V$ be a set, let $E$ be a
finite set and let $\mathrm{end}_1, \mathrm{end}_2 \colon E \to V$ be maps, read as the
undirected multigraph on $V$ whose edges are the elements of $E$, the edge $e$ joining
$\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$. Assume that it is connected: $V$ is nonempty, and
any two vertices are joined by a walk along its edges. Let $c \colon E \to \mathbb{R}$ satisfy
$c(e) > 0$ for every $e \in E$. Then, computed in $[0, \infty]$,

$$\sum_{t} \frac{\prod_{e \in t} c(e)}{\sum_{t'} \prod_{e \in t'} c(e)} = 1,$$

where $t$ and $t'$ run over the spanning trees of the multigraph: the sets $t \subseteq E$ such
that the simple graph on $V$ in which two distinct vertices are adjacent exactly when some edge of
$t$ joins them is a tree, no $e \in t$ has $\mathrm{end}_1(e) = \mathrm{end}_2(e)$, and no two
distinct edges of $t$ have the same unordered pair of endpoints.

Source: derived here, after [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning
forests* (authors' version of 27 January 2009, §3, p. 7)][benjamini2009forests]. -/
theorem sum_ofReal_prod_div_eq_one [Fintype E] {end₁ end₂ : E → V}
    (hconn : (underlyingGraph end₁ end₂).Connected) {c : E → ℝ} (hc : ∀ e, 0 < c e) :
    ∑ t : spanningTrees end₁ end₂, ENNReal.ofReal ((∏ e ∈ (t : Finset E), c e) /
      ∑ t' ∈ spanningTrees end₁ end₂, ∏ e ∈ t', c e) = 1 := by
  have hZ := sum_prod_spanningTrees_pos hconn hc
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ =>
      div_nonneg (Finset.prod_pos fun e _ => hc e).le hZ.le,
    ← Finset.sum_div, Finset.sum_coe_sort (spanningTrees end₁ end₂) (fun t => ∏ e ∈ t, c e),
    div_self hZ.ne', ENNReal.ofReal_one]

/-- **Weighted spanning-tree law.** Let $V$ be a set, let $E$ be a finite set and let
$\mathrm{end}_1, \mathrm{end}_2 \colon E \to V$ be maps, read as the undirected multigraph $G$ on
$V$ whose edges are the elements of $E$, the edge $e$ joining $\mathrm{end}_1(e)$ and
$\mathrm{end}_2(e)$: distinct edges may join the same two vertices, and an edge $e$ with
$\mathrm{end}_1(e) = \mathrm{end}_2(e)$ is a loop. Assume that $G$ is connected: $V$ is
nonempty, and any two vertices are joined by a walk along edges of $G$. Let
$c \colon E \to \mathbb{R}$ be conductances with $c(e) > 0$ for every $e \in E$.

A spanning tree of $G$ is a set $t \subseteq E$ such that the simple graph on $V$ in which two
distinct vertices are adjacent exactly when some edge of $t$ joins them is a tree, no edge of $t$
is a loop, and no two distinct edges of $t$ have the same unordered pair of endpoints. The
weighted spanning-tree law of $G$ with conductances $c$ is the probability distribution on the
finite set of spanning trees of $G$ under which a random spanning tree $T_G$ satisfies

$$\mathbb P(T_G = t) = \frac{\prod_{e \in t} c(e)}{\sum_{t'} \prod_{e \in t'} c(e)}$$

for every spanning tree $t$, where $t'$ runs over all spanning trees of $G$ and a product over
the empty set equals $1$.

Source: [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*
(authors' version of 27 January 2009, §1, p. 4, §2, pp. 5–6, and §3, p. 7)][benjamini2009forests],
for networks with at least two vertices; the description of spanning trees through the simple
graph on $V$, and the case of one vertex, are derived here, after §2, p. 5. -/
noncomputable def weightedSpanningTreeLaw [Fintype E] (end₁ end₂ : E → V)
    (hconn : (underlyingGraph end₁ end₂).Connected) (c : E → ℝ) (hc : ∀ e, 0 < c e) :
    PMF (spanningTrees end₁ end₂) :=
  PMF.ofFintype (fun t => ENNReal.ofReal ((∏ e ∈ (t : Finset E), c e) /
    ∑ t' ∈ spanningTrees end₁ end₂, ∏ e ∈ t', c e)) (sum_ofReal_prod_div_eq_one hconn hc)

@[simp]
theorem weightedSpanningTreeLaw_apply [Fintype E] (end₁ end₂ : E → V)
    (hconn : (underlyingGraph end₁ end₂).Connected) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (t : spanningTrees end₁ end₂) :
    weightedSpanningTreeLaw end₁ end₂ hconn c hc t =
      ENNReal.ofReal ((∏ e ∈ (t : Finset E), c e) /
        ∑ t' ∈ spanningTrees end₁ end₂, ∏ e ∈ t', c e) :=
  rfl

end EndpointMapMultigraph
