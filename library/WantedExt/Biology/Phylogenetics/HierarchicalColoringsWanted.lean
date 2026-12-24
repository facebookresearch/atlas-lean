/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.HierarchicalColorings
public import Mathlib.Data.List.TFAE
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Hierarchical and modularly-minimal colorings of cographs

A cograph is built from single vertices by disjoint unions and joins, and a binary cotree records
one such construction: its leaves are the vertices, and each inner node takes the join or the
disjoint union of the two graphs below it. A coloring is hierarchical along a binary cotree when
the two parts of every join get disjoint color sets and, at every disjoint union, the color set of
one part contains that of the other. Strong modules carry these notions to every graph: a module
is a set of vertices that each outside vertex sees entirely or not at all, and a strong module
overlaps no other module.

The wanted statement `hierarchical_greedy_and_modularly_minimal_colorings` says the following. A
coloring that is hierarchical along a binary cotree uses the chromatic number of colors on the
subgraph below every node, and a coloring that does so is hierarchical along that cotree. Every
greedy coloring of a cograph is hierarchical along every binary cotree, every binary cotree has a
hierarchical coloring, and one can be computed from the cotree in polynomial time. For a coloring
of a cograph, being hierarchical along some binary cotree, using the chromatic number of colors
below every node of some binary cotree, being modularly minimal and being hierarchical are
equivalent. Every finite graph has a hierarchical, a strictly hierarchical and a modularly-minimal
coloring.

The source states the greedy part as an equivalence, [D. I. Valdivia, M. Geiß, M. Hernández Rosales,
P. F. Stadler and M. Hellmuth, *Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2,
Lemma 2.4 and Theorem 2.6, p. 4) (not read; unverified)][valdivia2020hierarchical]. Only its
direction from greedy to hierarchical, Lemma 2.4 there, is stated here, because the other direction
fails: `Domains.Biology.Phylogenetics.HierarchicalColorings.exists_hierarchical_coloring_not_greedy`
proves that on the vertices $0, \dots, 4$ with the edges $01$, $02$, $03$ and $12$ the coloring
$(0, 1, 2, 1, 2)$ is hierarchical along every binary cotree of the graph but is not greedy.

## Implementation notes

* Binary cotrees, their codes, the colorings and the modules are the definitions of
  `Domains.Biology.Phylogenetics.HierarchicalColorings`.
* The existence statements color with natural numbers.
* Graphs are finite, as in the source, whose proofs induct on the number of vertices. For the
  polynomial-time clause, the vertices are `Fin n`, a binary cotree is given by its preorder code
  `BinaryCotree.code`, and the algorithm returns the list of the vertices' colors.

## References

* [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
  *Hierarchical and Modularly-Minimal Vertex Colorings* (not read;
  unverified)][valdivia2020hierarchical]
-/

public section

namespace WantedExt.Biology.Phylogenetics.HierarchicalColorings

open SimpleGraph MetaMathlibExt.ComplexityTheory Domains.Biology.Phylogenetics.HierarchicalColorings

variable {V : Type*}

/-- **Hierarchical, greedy and modularly-minimal colorings of cographs.** Let $G$ be a simple graph
on a finite vertex set $V$, and consider its colorings with colors in a type $C$, in which adjacent
vertices get different colors. Write $\sigma(W)$ for the set of colors that a coloring $\sigma$
gives the vertices of $W$, $G[X]$ for the subgraph induced on a vertex set $X$, and $\chi$ for the
chromatic number. For a binary cotree $T$ of $G$ and a node $u$ of $T$, let $G(u)$ be the subgraph
induced on the set $V(G(u))$ of vertices at the leaves below $u$. Call $G$ a cograph when it has a
binary cotree. Then:

1. a coloring $\sigma$ that is hierarchical along a binary cotree $T$ of $G$ uses $\chi(G)$
   colors, $|\sigma(V)| = \chi(G)$, and $|\sigma(V(G(u)))| = \chi(G(u))$ at every node $u$ of $T$;
   conversely, a coloring with $|\sigma(V(G(u)))| = \chi(G(u))$ at every node $u$ of a binary
   cotree $T$ of $G$ is hierarchical along $T$;
2. every greedy coloring of $G$ is hierarchical along every binary cotree of $G$; for every binary
   cotree $T$ of $G$, some coloring of $G$ with natural numbers as colors is hierarchical along $T$;
   and one such coloring can be computed in polynomial time: a single function, computable in
   polynomial time, maps the preorder code of every binary cotree $T$ of every simple graph $H$ on
   the vertices $0, \dots, n - 1$ to a list whose entry at each vertex $v$ is the color of $v$ in a
   coloring of $H$ with natural numbers as colors that is hierarchical along $T$;
3. if $G$ is a cograph, then for every coloring $\sigma$ of $G$ the following are equivalent:
   $\sigma$ is hierarchical along some binary cotree of $G$; $|\sigma(V(G(u)))| = \chi(G(u))$ at
   every node $u$ of some binary cotree of $G$; $\sigma$ is modularly minimal; and $\sigma$ is
   hierarchical;
4. $G$ has a hierarchical coloring, a strictly hierarchical coloring and a modularly-minimal
   coloring, each with natural numbers as colors.

Here a binary cotree of $G$ is a rooted tree whose inner nodes have two children each and carry a
label, join or disjoint union, and whose leaves carry the vertices of $G$, each exactly once, such
that at every inner node the vertices below one child are all adjacent to those below the other
for a join and none of them is adjacent to any of those for a disjoint union. A coloring is
hierarchical along such a tree when, at every inner node, the color sets of the vertices below the
two children are disjoint for a join and one contains the other for a disjoint union. A coloring
$\sigma$ is greedy when its colors can be ranked and its vertices numbered so that each vertex has,
for every color of $\sigma$ ranked below its own, a neighbor of that color numbered before it. The
preorder code of a binary cotree lists its nodes in preorder, a leaf carrying $v$ as $(0, v)$ and an
inner node with label $t$ ($1$ for a join, $0$ for a disjoint union) as $(1, t)$; polynomial time is
measured in the canonical bitstring encodings of lists of pairs of natural numbers and of lists of
natural numbers. A module of $G[X]$ is a nonempty subset of $X$ that every other vertex of $X$ sees
entirely or not at all, a strong module is a module overlapping no other module, and the maximal
strong modules of $G[X]$ are its strong modules other than $X$ that lie in no strong module of
$G[X]$ other than $X$ and themselves. A coloring $\sigma$ is modularly minimal when
$|\sigma(X)| = \chi(G[X])$ for every strong module $X$ of $G$; it is hierarchical when, for every
strong module $X$ of $G$ with $G[X]$ disconnected, the color set of some maximal strong module of
$G[X]$ contains those of all of them; and it is strictly hierarchical when, for every such $X$, the
color sets of any two maximal strong modules of $G[X]$ are nested.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, Theorems 2.2, 2.7 and 2.8,
Corollaries 2.3 and 2.5, and Lemma 2.4 and Theorem 2.6 (stated there as an equivalence), pp. 4–5;
Section 3, Theorems 3.3, 3.7 and 3.8, pp. 7 and 9) (not read;
unverified)][valdivia2020hierarchical], whose Theorem 2.8
states the polynomial-time algorithm with both the graph and the cotree as input, and whose
Theorem 3.7 states the second of the four equivalent conditions for the binary cotree of the
first. -/
public theorem_wanted hierarchical_greedy_and_modularly_minimal_colorings [Finite V]
    (G : SimpleGraph V) (C : Type*) :
    (∀ (T : BinaryCotree V) (σ : G.Coloring C), IsHierarchicalAlong σ T →
      (Set.range σ).encard = G.chromaticNumber ∧ IsMinimalAlong σ T) ∧
    (∀ (T : BinaryCotree V) (σ : G.Coloring C), T.IsCotreeOf G → IsMinimalAlong σ T →
      IsHierarchicalAlong σ T) ∧
    (∀ σ : G.Coloring C, IsGreedy σ →
      ∀ T : BinaryCotree V, T.IsCotreeOf G → IsHierarchicalAlong σ T) ∧
    (∀ T : BinaryCotree V, T.IsCotreeOf G → ∃ σ : G.Coloring ℕ, IsHierarchicalAlong σ T) ∧
    (∃ f : List (ℕ × ℕ) → List ℕ, IsPolyTime f ∧
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (T : BinaryCotree (Fin n)), T.IsCotreeOf H →
        ∃ σ : H.Coloring ℕ, IsHierarchicalAlong σ T ∧
          ∀ v : Fin n, (f (T.code Fin.val))[(v : ℕ)]? = some (σ v)) ∧
    ((∃ T : BinaryCotree V, T.IsCotreeOf G) → ∀ σ : G.Coloring C,
      [∃ T : BinaryCotree V, IsHierarchicalAlong σ T,
        ∃ T : BinaryCotree V, T.IsCotreeOf G ∧ IsMinimalAlong σ T,
        IsModularlyMinimal σ, IsHierarchical σ].TFAE) ∧
    (∃ σ : G.Coloring ℕ, IsHierarchical σ) ∧ (∃ σ : G.Coloring ℕ, IsStrictlyHierarchical σ) ∧
      ∃ σ : G.Coloring ℕ, IsModularlyMinimal σ

end WantedExt.Biology.Phylogenetics.HierarchicalColorings
