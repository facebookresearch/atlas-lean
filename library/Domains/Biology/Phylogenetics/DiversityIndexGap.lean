/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PhylogeneticShapley

/-!
# Phylogenetic diversity and summed diversity indices

Trees are digraphs with edges directed away from the root (`Digraph.IsRootedTree`), with edge
lengths `length u v` on the edges `u → v` and taxa labelling vertices, as for the Fair Proportion
index `WantedExt.Biology.PhylogeneticShapleyWanted.fairProportion` and the rooted phylogenetic
diversity `WantedExt.Biology.PhylogeneticShapleyWanted.rootedPD`; `totalLength` and
`equalSplits` are written in the form of `rootedPD` and `fairProportion`. This module adds the
notions needed to compare the phylogenetic diversity of a set of taxa with the sum of the
diversity indices of its members:

* `IsBinaryTree`: a rooted tree in which every vertex that is not a leaf has two children;
* `totalLength`: the total length of the edges;
* `equalSplits`: the Equal Splits index, which divides the length of an edge on the path to a taxon
  by the product of the numbers of children of the vertices on that path from the lower end of the
  edge, other than the taxon's own vertex;
* `diversityDifference`: the phylogenetic diversity of a set of taxa minus the sum of an index over
  its members;
* `IsTaxonChain`: a set of taxa whose parents run down a directed path that starts at a given
  vertex, one taxon at each parent except that the two lowest taxa may share a parent.

## Notes

The source defines chains to have at least two taxa (Section 2, "Cherries and chains", p. 6) and
states Theorem 4.2 for every $k \le n - 1$ (Section 4, p. 12; Theorem 4.2, p. 14). At
$k = n - 1$, where the set $X - Y$ of taxa outside $Y$ has one taxon, the proof of Theorem 4.2
calls $X - Y$ a chain with first parent $v$ (p. 17, through Lemma 4.3, p. 15), and Figure 2(ii)
(p. 13) draws $X - Y = \{x_1, \dots, x_t\}$ in the same way. `IsTaxonChain` also counts a single
taxon as a chain, whose first parent is a parent of it.

## References

- M. Bordewich and C. Semple, "Quantifying the difference between phylogenetic diversity and
  diversity indices", arXiv:2304.10725v1 (2023): rooted binary phylogenetic trees, total length and
  phylogenetic diversity (Section 1, p. 2), the Fair Proportion and Equal Splits indices (Section 1,
  p. 3), the diversity difference (Section 1, equation (3), p. 4), chains (Section 2, "Cherries and
  chains", p. 6).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.DiversityIndexGap

open WantedExt.Biology.PhylogeneticShapleyWanted

variable {V X : Type*}

/-- **Rooted binary trees**

Let $G$ be a digraph on a finite vertex set and $r$ a vertex. $G$ is a rooted binary tree with root
$r$ when it is a rooted tree with root $r$ (`Digraph.IsRootedTree`), with edges directed away from
the root, in which every vertex that is not a leaf (a vertex with no child) has exactly two
children.

Source: M. Bordewich and C. Semple, "Quantifying the difference between phylogenetic diversity and
diversity indices", arXiv:2304.10725v1 (2023), Section 1 (p. 2). -/
def IsBinaryTree [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (root : V) : Prop :=
  G.IsRootedTree root ∧ ∀ v ∉ G.leaves, (Finset.univ.filter (G.Adj v)).card = 2

/-- **Total length of a tree**

Let $G$ be a digraph on a finite vertex set with a real length $\ell(u, v)$ on each edge
$u \to v$. The total length of $G$ is the sum $L = \sum_{u \to v} \ell(u, v)$ of the lengths of
its edges.

Source: introduced here, for the total length $L(\mathcal T, \ell)$ of M. Bordewich and
C. Semple, "Quantifying the difference between phylogenetic diversity and diversity indices",
arXiv:2304.10725v1 (2023), Section 1 (p. 2), which is defined there for rooted binary
phylogenetic trees with nonnegative edge lengths. -/
noncomputable def totalLength [Fintype V] (G : Digraph V) (length : V → V → ℝ) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => G.Adj e.1 e.2), length e.1 e.2

/-- **Equal Splits index**

Let $G$ be a digraph on a finite vertex set, with a real length $\ell(e)$ on each edge $e$ and taxa
labelling vertices. The Equal Splits index of a taxon $x$ is

$$ES(x) = \sum_{e} \frac{\ell(e)}{\Pi(e, x)},$$

summed over the edges $e = (u, v)$ such that the vertex of $x$ can be reached from $v$ by a
directed path, possibly of length $0$, where $\Pi(e, x)$ is the product of the numbers of children
of the vertices $w$ that can be reached from $v$ in this way and from which the vertex of $x$ can be
reached by a directed path of positive length. An empty product is $1$.

Source: introduced here, for the Equal Splits index of M. Bordewich and C. Semple, "Quantifying
the difference between phylogenetic diversity and diversity indices", arXiv:2304.10725v1 (2023),
Section 1 (p. 3), which is defined there for rooted binary phylogenetic trees with nonnegative edge
lengths and the taxa at the leaves, with $\Pi(e, x) = 1$ on the edge into $x$ and otherwise the
product of the out-degrees of the vertices from $v$ down to the parent of $x$, a power of $2$. -/
noncomputable def equalSplits [Fintype V] [Fintype X] (G : Digraph V) (label : X → V)
    (length : V → V → ℝ) (a : X) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter
      (fun e => G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G label e.2),
    length e.1 e.2 / ∏ w ∈ Finset.univ.filter
      (fun w => Relation.ReflTransGen G.Adj e.2 w ∧ Relation.TransGen G.Adj w (label a)),
      ((Finset.univ.filter (G.Adj w)).card : ℝ)

/-- **Diversity difference**

Let $G$ be a digraph on a finite vertex set, with a real length on each edge and taxa labelling
vertices, let $\varphi$ be a real-valued function on the taxa, and let $Y$ be a set of taxa. The
diversity difference of $Y$ is

$$\Delta_\varphi(Y) = PD(Y) - \sum_{x \in Y} \varphi(x),$$

where the phylogenetic diversity $PD(Y)$ (`rootedPD`) is the total length of the edges $(u, v)$
such that the vertex of some taxon of $Y$ can be reached from $v$.

Source: introduced here, for the diversity difference of M. Bordewich and C. Semple, "Quantifying
the difference between phylogenetic diversity and diversity indices", arXiv:2304.10725v1 (2023),
Section 1, equation (3) (p. 4), which is defined there for a phylogenetic diversity index, a
function with nonnegative values summing to $PD(X)$ (p. 3), on a rooted binary phylogenetic tree
with nonnegative edge lengths. -/
noncomputable def diversityDifference [Fintype V] [Fintype X] (G : Digraph V) (label : X → V)
    (length : V → V → ℝ) (φ : X → ℝ) (Y : Finset X) : ℝ :=
  rootedPD G label length ↑Y - ∑ x ∈ Y, φ x

/-- **Chains of taxa**

Let $G$ be a digraph with taxa labelling vertices, let $S$ be a finite set of $t$ taxa and $v$ a
vertex. $S$ is a chain with first parent $v$ when it is nonempty and its taxa can be ordered
$a_1, \dots, a_t$, with a parent $p_i$ of each $a_i$, so that $p_t = v$ and, for $1 \le i < t$,
either $p_{i+1}$ is a parent of $p_i$, or $i = 1$ and $p_2 = p_1$, in which case $a_1$ and $a_2$
have the same parent. A single taxon is a chain whose first parent is a parent of it, and the
empty set is not a chain.

Source: introduced here, for the chains of M. Bordewich and C. Semple, "Quantifying the difference
between phylogenetic diversity and diversity indices", arXiv:2304.10725v1 (2023), Section 2,
"Cherries and chains" (p. 6), which are defined there in rooted binary phylogenetic trees and
have at least two taxa. -/
def IsTaxonChain (G : Digraph V) (label : X → V) (S : Finset X) (v : V) : Prop :=
  S.Nonempty ∧ ∃ (a : Fin S.card → X) (p : Fin S.card → V), Function.Injective a ∧
    (∀ i, a i ∈ S) ∧ (∀ i, G.Adj (p i) (label (a i))) ∧
    (∀ i : Fin S.card, i.val + 1 = S.card → p i = v) ∧
    ∀ i j : Fin S.card, j.val = i.val + 1 → G.Adj (p j) (p i) ∨ (i.val = 0 ∧ p j = p i)

end Domains.Biology.Phylogenetics.DiversityIndexGap
