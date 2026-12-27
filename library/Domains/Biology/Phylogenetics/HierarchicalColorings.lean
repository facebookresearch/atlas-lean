/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Binary cotrees and hierarchical colorings of cographs

A cograph is built from single vertices by disjoint unions and joins, and a binary cotree records
one such construction: its leaves are the vertices, and each inner node takes the join or the
disjoint union of the two graphs below it. A coloring is hierarchical along a binary cotree when
the two parts of every join get disjoint color sets and, at every disjoint union, the color set of
one part contains that of the other. Strong modules carry these notions to every graph: a module
is a set of vertices that each outside vertex sees entirely or not at all, and a strong module
overlaps no other module. This module defines these notions, following the reference below, and
shows that a coloring of a cograph that is hierarchical along every binary cotree need not be
greedy.

## Main definitions

* `BinaryCotree`, with its leaves `BinaryCotree.leaves`, its nodes `BinaryCotree.nodes`, the
  binary cotrees `BinaryCotree.IsCotreeOf` of a graph and the preorder code `BinaryCotree.code`.
* `IsHierarchicalAlong`, `IsMinimalAlong`: colorings hierarchical along a binary cotree, and
  colorings using the chromatic number of colors below every node of one.
* `IsGreedy`: greedy colorings.
* `IsModuleIn`, `IsStrongModuleIn`, `IsMaximalStrongModuleIn`: modules, strong modules and maximal
  strong modules of an induced subgraph.
* `IsHierarchical`, `IsStrictlyHierarchical`, `IsModularlyMinimal`: hierarchical, strictly
  hierarchical and modularly-minimal colorings.

## Main results

* `exists_hierarchical_coloring_not_greedy`: on the vertices $0, \dots, 4$ with the edges $01$,
  $02$, $03$ and $12$, the coloring $(0, 1, 2, 1, 2)$ is hierarchical along every binary cotree of
  the graph, and the graph has one, yet the coloring is not greedy.

## Implementation notes

* A binary cotree is an inductive tree with a vertex at each leaf and a Boolean at each inner node,
  `true` for a join. Its nodes are its subtrees, and the graph at a node is the subgraph induced on
  the node's leaves.
* Modules, strong modules and maximal strong modules are taken inside a vertex set `X`. This
  describes those of the subgraph induced on `X` without passing to a subtype.
* A greedy coloring is given by a ranking of the colors it uses and a numbering of the vertices,
  in which every vertex sees, on neighbors numbered before it, each color ranked below its own.
* Colorings are Mathlib's proper colorings `SimpleGraph.Coloring`, with any type of colors.

## References

* [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
  *Hierarchical and Modularly-Minimal Vertex Colorings* (not read;
  unverified)][valdivia2020hierarchical]
-/

public section

namespace Domains.Biology.Phylogenetics.HierarchicalColorings

open SimpleGraph

variable {V C : Type*}

/-- **Binary cotrees.** A binary cotree on a vertex type $V$ is a finite rooted tree in which every
inner node has exactly two children, every leaf carries a vertex of $V$, and every inner node
carries a label $t \in \{0, 1\}$: $t = 1$ (`true`) for a join and $t = 0$ (`false`) for a disjoint
union.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, p. 2) (not read;
unverified)][valdivia2020hierarchical], where an inner node of a cotree may have more than two
children. -/
inductive BinaryCotree (V : Type*) where
  /-- The leaf carrying the vertex `v`. -/
  | leaf (v : V) : BinaryCotree V
  /-- The inner node with label `join` (`true` for a join, `false` for a disjoint union) and the
  subtrees `left` and `right` below it. -/
  | node (join : Bool) (left right : BinaryCotree V) : BinaryCotree V

namespace BinaryCotree

/-- **Leaves of a binary cotree.** The set $L(T)$ of vertices carried by the leaves of a binary
cotree $T$: $\{v\}$ for the leaf carrying the vertex $v$, and $L(T_1) \cup L(T_2)$ for an inner node
with subtrees $T_1$ and $T_2$.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, p. 2) (not read;
unverified)][valdivia2020hierarchical]. -/
def leaves : BinaryCotree V → Set V
  | leaf v => {v}
  | node _ l r => l.leaves ∪ r.leaves

-- The leaves of a leaf.
theorem leaves_leaf (v : V) : (leaf v).leaves = {v} := by
  rw [leaves]

-- The leaves of an inner node.
theorem leaves_node (t : Bool) (l r : BinaryCotree V) :
    (node t l r).leaves = l.leaves ∪ r.leaves := by
  rw [leaves]

/-- **Nodes of a binary cotree.** The nodes of a binary cotree $T$, each given by the subtree
$T(u)$ rooted at the node $u$: for a leaf, the leaf itself; for an inner node with subtrees $T_1$
and $T_2$, the whole tree together with the nodes of $T_1$ and those of $T_2$.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, p. 2) (not read;
unverified)][valdivia2020hierarchical]. -/
def nodes : BinaryCotree V → Set (BinaryCotree V)
  | leaf v => {leaf v}
  | node t l r => insert (node t l r) (l.nodes ∪ r.nodes)

-- The nodes of a leaf.
theorem nodes_leaf (v : V) : (leaf v).nodes = {leaf v} := by
  rw [nodes]

-- The nodes of an inner node.
theorem nodes_node (t : Bool) (l r : BinaryCotree V) :
    (node t l r).nodes = insert (node t l r) (l.nodes ∪ r.nodes) := by
  rw [nodes]

/-- **Binary cotrees of a graph.** Let $G$ be a simple graph on a vertex type $V$. A binary cotree
$T$ on $V$ is a binary cotree of $G$ when its leaves carry every vertex of $V$ and, at every inner
node $u$ of $T$ with subtrees $T_1$ and $T_2$, the leaf sets $L(T_1)$ and $L(T_2)$ are disjoint and
a vertex of $L(T_1)$ and a vertex of $L(T_2)$ are adjacent in $G$ exactly when $u$ has label $1$.
That is, each vertex is carried by exactly one leaf, and the subgraph $G(u)$ that $G$ induces on the
leaves below a node $u$ is the join of the subgraphs at the two children of $u$ when $u$ has label
$1$, and their disjoint union when $u$ has label $0$.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, p. 2) (not read;
unverified)][valdivia2020hierarchical], which calls such a tree, binary or not, a cotree of $G$. -/
def IsCotreeOf (T : BinaryCotree V) (G : SimpleGraph V) : Prop :=
  T.leaves = Set.univ ∧ ∀ t l r, node t l r ∈ T.nodes →
    Disjoint l.leaves r.leaves ∧ ∀ x ∈ l.leaves, ∀ y ∈ r.leaves, (G.Adj x y ↔ t = true)

-- The defining conditions of a binary cotree of a graph.
theorem isCotreeOf_iff {T : BinaryCotree V} {G : SimpleGraph V} :
    T.IsCotreeOf G ↔ T.leaves = Set.univ ∧ ∀ t l r, node t l r ∈ T.nodes →
      Disjoint l.leaves r.leaves ∧ ∀ x ∈ l.leaves, ∀ y ∈ r.leaves, (G.Adj x y ↔ t = true) :=
  Iff.rfl

/-- **Preorder code of a binary cotree.** Let $e$ number the vertices of $V$ by natural numbers. The
code of a binary cotree $T$ is the list of pairs of natural numbers that records the nodes of $T$ in
preorder, each inner node before the nodes of its left subtree and these before the nodes of its
right subtree: a leaf carrying the vertex $v$ is recorded as $(0, e(v))$, and an inner node with
label $t \in \{0, 1\}$ as $(1, t)$.

Source: derived here. -/
def code (e : V → ℕ) : BinaryCotree V → List (ℕ × ℕ)
  | leaf v => [(0, e v)]
  | node t l r => (1, t.toNat) :: (l.code e ++ r.code e)

-- The code of a leaf.
theorem code_leaf (e : V → ℕ) (v : V) : (leaf v).code e = [(0, e v)] := by
  rw [code]

-- The code of an inner node.
theorem code_node (e : V → ℕ) (t : Bool) (l r : BinaryCotree V) :
    (node t l r).code e = (1, t.toNat) :: (l.code e ++ r.code e) := by
  rw [code]

end BinaryCotree

open BinaryCotree

variable {G : SimpleGraph V}

/-- **Hierarchical colorings along a binary cotree.** Let $\sigma$ be a coloring of a simple graph
$G$, so that adjacent vertices get different colors, and write $\sigma(W)$ for the set of colors of
the vertices of $W$. Then $\sigma$ is hierarchical along a binary cotree $T$ when $T$ is a binary
cotree of $G$ and, at every inner node of $T$ with subtrees $T_1$ and $T_2$, the color sets
$\sigma(L(T_1))$ and $\sigma(L(T_2))$ of the vertices below the two children are disjoint if the
node has label $1$ (a join), and one of them contains the other if the node has label $0$ (a
disjoint union).

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, Definition 2.2 and rules
(K1)–(K3), p. 3) (not read; unverified)][valdivia2020hierarchical], which calls such a coloring
hierarchical with respect to $T$. -/
def IsHierarchicalAlong (σ : G.Coloring C) (T : BinaryCotree V) : Prop :=
  T.IsCotreeOf G ∧ ∀ l r,
    (node true l r ∈ T.nodes → Disjoint (σ '' l.leaves) (σ '' r.leaves)) ∧
    (node false l r ∈ T.nodes → σ '' l.leaves ⊆ σ '' r.leaves ∨ σ '' r.leaves ⊆ σ '' l.leaves)

-- The defining conditions of a coloring hierarchical along a binary cotree.
theorem isHierarchicalAlong_iff {σ : G.Coloring C} {T : BinaryCotree V} :
    IsHierarchicalAlong σ T ↔ T.IsCotreeOf G ∧ ∀ l r,
      (node true l r ∈ T.nodes → Disjoint (σ '' l.leaves) (σ '' r.leaves)) ∧
      (node false l r ∈ T.nodes → σ '' l.leaves ⊆ σ '' r.leaves ∨ σ '' r.leaves ⊆ σ '' l.leaves) :=
  Iff.rfl

/-- **Colorings minimal along a binary cotree.** A coloring $\sigma$ of a simple graph $G$ is
minimal along a binary cotree $T$ when, at every node $u$ of $T$, it uses exactly $\chi(G(u))$
colors on the subgraph $G(u)$ that $G$ induces on the set $L(T(u))$ of vertices at the leaves below
$u$: $|\sigma(L(T(u)))| = \chi(G(u))$, where $\chi$ is the chromatic number.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, Definition 2.3, p. 5) (not read;
unverified)][valdivia2020hierarchical], which calls such a coloring $(T, t)$-minimal and defines it
for a cotree $(T, t)$ of a cograph $G$. -/
def IsMinimalAlong (σ : G.Coloring C) (T : BinaryCotree V) : Prop :=
  ∀ u ∈ T.nodes, (σ '' u.leaves).encard = (G.induce u.leaves).chromaticNumber

-- The defining condition of a coloring minimal along a binary cotree.
theorem isMinimalAlong_iff {σ : G.Coloring C} {T : BinaryCotree V} :
    IsMinimalAlong σ T ↔
      ∀ u ∈ T.nodes, (σ '' u.leaves).encard = (G.induce u.leaves).chromaticNumber :=
  Iff.rfl

/-- **Greedy colorings.** A coloring $\sigma$ of a simple graph $G$ on $V$ is greedy when, for some
ranking of the colors in $\sigma(V)$ by distinct natural numbers and some numbering of the vertices
by distinct natural numbers, every vertex $v$ gets the lowest-ranked color of $\sigma(V)$ that no
neighbor of $v$ numbered below $v$ has: each color of $\sigma(V)$ ranked below $\sigma(v)$ is the
color of a neighbor of $v$ numbered below $v$, while $\sigma(v)$, as $\sigma$ is a coloring, is the
color of no neighbor of $v$.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, p. 2) (not read;
unverified)][valdivia2020hierarchical]. -/
def IsGreedy (σ : G.Coloring C) : Prop :=
  ∃ (rank : C → ℕ) (order : V → ℕ), Set.InjOn rank (Set.range σ) ∧ Function.Injective order ∧
    ∀ v, ∀ c ∈ Set.range σ, rank c < rank (σ v) → ∃ w, G.Adj v w ∧ order w < order v ∧ σ w = c

-- The defining condition of a greedy coloring.
theorem isGreedy_iff {σ : G.Coloring C} :
    IsGreedy σ ↔
      ∃ (rank : C → ℕ) (order : V → ℕ), Set.InjOn rank (Set.range σ) ∧ Function.Injective order ∧
        ∀ v, ∀ c ∈ Set.range σ, rank c < rank (σ v) →
          ∃ w, G.Adj v w ∧ order w < order v ∧ σ w = c :=
  Iff.rfl

/-- **Modules of an induced subgraph.** Let $G$ be a simple graph on $V$ and $X$ a set of vertices.
A set $M$ is a module of the subgraph $G[X]$ that $G$ induces on $X$ when $M$ is a nonempty subset
of $X$ and every vertex of $X \setminus M$ is adjacent either to every vertex of $M$ or to none of
them. The modules of $G$ are those of $G[V]$.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 3, Definition 3.1, p. 6) (not read;
unverified)][valdivia2020hierarchical], applied to the graph $G[X]$. -/
def IsModuleIn (G : SimpleGraph V) (X M : Set V) : Prop :=
  M.Nonempty ∧ M ⊆ X ∧ ∀ y ∈ X \ M, (∀ m ∈ M, ¬ G.Adj y m) ∨ ∀ m ∈ M, G.Adj y m

-- The defining conditions of a module of an induced subgraph.
theorem isModuleIn_iff {G : SimpleGraph V} {X M : Set V} :
    IsModuleIn G X M ↔
      M.Nonempty ∧ M ⊆ X ∧ ∀ y ∈ X \ M, (∀ m ∈ M, ¬ G.Adj y m) ∨ ∀ m ∈ M, G.Adj y m :=
  Iff.rfl

/-- **Strong modules of an induced subgraph.** Let $G$ be a simple graph on $V$ and $X$ a set of
vertices. A module $M$ of the subgraph $G[X]$ that $G$ induces on $X$ is strong when it overlaps no
module of $G[X]$: for every module $N$ of $G[X]$, $M \subseteq N$, $N \subseteq M$ or
$M \cap N = \emptyset$. Here a module of $G[X]$ is a nonempty subset of $X$ that every other vertex
of $X$ sees entirely or not at all. The strong modules of $G$ are those of $G[V]$.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 3, Definition 3.1, p. 6) (not read;
unverified)][valdivia2020hierarchical], applied to the graph $G[X]$. -/
def IsStrongModuleIn (G : SimpleGraph V) (X M : Set V) : Prop :=
  IsModuleIn G X M ∧ ∀ N, IsModuleIn G X N → M ⊆ N ∨ N ⊆ M ∨ Disjoint M N

-- The defining conditions of a strong module of an induced subgraph.
theorem isStrongModuleIn_iff {G : SimpleGraph V} {X M : Set V} :
    IsStrongModuleIn G X M ↔
      IsModuleIn G X M ∧ ∀ N, IsModuleIn G X N → M ⊆ N ∨ N ⊆ M ∨ Disjoint M N :=
  Iff.rfl

/-- **Maximal strong modules of an induced subgraph.** Let $G$ be a simple graph on $V$ and $X$ a
set of vertices. A set $M$ is a maximal strong module of the subgraph $G[X]$ that $G$ induces on
$X$ when $M$ is a strong module of $G[X]$ other than $X$, and no strong module of $G[X]$ other than
$X$ strictly contains $M$. Here a strong module of $G[X]$ is a nonempty subset of $X$ that every
other vertex of $X$ sees entirely or not at all and that overlaps no other such subset.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 3, p. 6) (not read;
unverified)][valdivia2020hierarchical], which, when $X$ has at least two vertices, calls the set of
these modules the maximal modular partition $P_{\max}(G[X])$ of $G[X]$. -/
def IsMaximalStrongModuleIn (G : SimpleGraph V) (X M : Set V) : Prop :=
  IsStrongModuleIn G X M ∧ M ≠ X ∧ ∀ N, IsStrongModuleIn G X N → N ≠ X → M ⊆ N → N = M

-- The defining conditions of a maximal strong module of an induced subgraph.
theorem isMaximalStrongModuleIn_iff {G : SimpleGraph V} {X M : Set V} :
    IsMaximalStrongModuleIn G X M ↔
      IsStrongModuleIn G X M ∧ M ≠ X ∧ ∀ N, IsStrongModuleIn G X N → N ≠ X → M ⊆ N → N = M :=
  Iff.rfl

/-- **Hierarchical colorings.** A coloring $\sigma$ of a simple graph $G$ on $V$ is hierarchical
when, for every strong module $X$ of $G$ whose induced subgraph $G[X]$ is disconnected, some
maximal strong module $M$ of $G[X]$ satisfies $\sigma(M') \subseteq \sigma(M)$ for every maximal
strong module $M'$ of $G[X]$. Here $\sigma(W)$ is the set of colors of the vertices of $W$; a
module of $G[X]$ is a nonempty subset of $X$ that every other vertex of $X$ sees entirely or not at
all; a strong module overlaps no other module; and the maximal strong modules of $G[X]$ are its
strong modules other than $X$ that lie in no strong module of $G[X]$ other than $X$ and themselves.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 3, Definition 3.2, p. 7) (not read;
unverified)][valdivia2020hierarchical]. -/
def IsHierarchical (σ : G.Coloring C) : Prop :=
  ∀ X, IsStrongModuleIn G Set.univ X → ¬ (G.induce X).Connected →
    ∃ M, IsMaximalStrongModuleIn G X M ∧ ∀ M', IsMaximalStrongModuleIn G X M' → σ '' M' ⊆ σ '' M

-- The defining condition of a hierarchical coloring.
theorem isHierarchical_iff {σ : G.Coloring C} :
    IsHierarchical σ ↔ ∀ X, IsStrongModuleIn G Set.univ X → ¬ (G.induce X).Connected →
      ∃ M, IsMaximalStrongModuleIn G X M ∧
        ∀ M', IsMaximalStrongModuleIn G X M' → σ '' M' ⊆ σ '' M :=
  Iff.rfl

/-- **Strictly hierarchical colorings.** A coloring $\sigma$ of a simple graph $G$ on $V$ is
strictly hierarchical when, for every strong module $X$ of $G$ whose induced subgraph $G[X]$ is
disconnected, any two maximal strong modules $M$ and $M'$ of $G[X]$ satisfy
$\sigma(M) \subseteq \sigma(M')$ or $\sigma(M') \subseteq \sigma(M)$. Here $\sigma(W)$ is the set
of colors of the vertices of $W$; a module of $G[X]$ is a nonempty subset of $X$ that every other
vertex of $X$ sees entirely or not at all; a strong module overlaps no other module; and the
maximal strong modules of $G[X]$ are its strong modules other than $X$ that lie in no strong module
of $G[X]$ other than $X$ and themselves.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 3, Definition 3.3, p. 7) (not read;
unverified)][valdivia2020hierarchical]. -/
def IsStrictlyHierarchical (σ : G.Coloring C) : Prop :=
  ∀ X, IsStrongModuleIn G Set.univ X → ¬ (G.induce X).Connected →
    ∀ M M', IsMaximalStrongModuleIn G X M → IsMaximalStrongModuleIn G X M' →
      σ '' M ⊆ σ '' M' ∨ σ '' M' ⊆ σ '' M

-- The defining condition of a strictly hierarchical coloring.
theorem isStrictlyHierarchical_iff {σ : G.Coloring C} :
    IsStrictlyHierarchical σ ↔ ∀ X, IsStrongModuleIn G Set.univ X → ¬ (G.induce X).Connected →
      ∀ M M', IsMaximalStrongModuleIn G X M → IsMaximalStrongModuleIn G X M' →
        σ '' M ⊆ σ '' M' ∨ σ '' M' ⊆ σ '' M :=
  Iff.rfl

/-- **Modularly-minimal colorings.** A coloring $\sigma$ of a simple graph $G$ on $V$ is modularly
minimal when it uses exactly $\chi(G[X])$ colors on every strong module $X$ of $G$:
$|\sigma(X)| = \chi(G[X])$, where $\sigma(X)$ is the set of colors of the vertices of $X$, $G[X]$
the subgraph induced on $X$ and $\chi$ the chromatic number. A strong module of $G$ is a nonempty
set of vertices that every outside vertex sees entirely or not at all and that overlaps no other
such set.

Source: [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and M. Hellmuth,
*Hierarchical and Modularly-Minimal Vertex Colorings* (Section 3, Definition 3.4, p. 8) (not read;
unverified)][valdivia2020hierarchical]. -/
def IsModularlyMinimal (σ : G.Coloring C) : Prop :=
  ∀ X, IsStrongModuleIn G Set.univ X → (σ '' X).encard = (G.induce X).chromaticNumber

-- The defining condition of a modularly-minimal coloring.
theorem isModularlyMinimal_iff {σ : G.Coloring C} :
    IsModularlyMinimal σ ↔
      ∀ X, IsStrongModuleIn G Set.univ X → (σ '' X).encard = (G.induce X).chromaticNumber :=
  Iff.rfl

/-! ### A coloring hierarchical along every binary cotree that is not greedy -/

section Counterexample

-- The proof of `exists_hierarchical_coloring_not_greedy`: the leaves of every node of a binary
-- cotree of the graph form a module of it, and a finite check over all pairs of sets of vertices
-- then shows that the two parts of every disjoint union get nested color sets. The isolated vertex
-- `4` forces color `2` to be ranked first in any greedy ranking, and then vertex `3`, whose only
-- neighbor has color `0`, would have to see color `2`.

private lemma mem_nodes_trans : ∀ (T : BinaryCotree V) {S U : BinaryCotree V},
    S ∈ T.nodes → U ∈ S.nodes → U ∈ T.nodes
  | .leaf v, S, U, hS, hU => by
      simp only [nodes, Set.mem_singleton_iff] at hS
      subst hS
      exact hU
  | .node t l r, S, U, hS, hU => by
      simp only [nodes, Set.mem_insert_iff, Set.mem_union] at hS ⊢
      rcases hS with rfl | hS | hS
      · simpa only [nodes, Set.mem_insert_iff, Set.mem_union] using hU
      · exact Or.inr (Or.inl (mem_nodes_trans l hS hU))
      · exact Or.inr (Or.inr (mem_nodes_trans r hS hU))

private lemma self_mem_nodes (T : BinaryCotree V) : T ∈ T.nodes := by
  cases T <;> simp [nodes]

private lemma leaves_subset_of_mem_nodes : ∀ (T : BinaryCotree V) {S : BinaryCotree V},
    S ∈ T.nodes → S.leaves ⊆ T.leaves
  | .leaf v, S, hS => by
      simp only [nodes, Set.mem_singleton_iff] at hS
      subst hS
      exact le_rfl
  | .node t l r, S, hS => by
      simp only [nodes, Set.mem_insert_iff, Set.mem_union] at hS
      rcases hS with rfl | hS | hS
      · exact le_rfl
      · exact (leaves_subset_of_mem_nodes l hS).trans Set.subset_union_left
      · exact (leaves_subset_of_mem_nodes r hS).trans Set.subset_union_right

private lemma leaves_nonempty : ∀ T : BinaryCotree V, T.leaves.Nonempty
  | .leaf v => ⟨v, rfl⟩
  | .node _ l _ => (leaves_nonempty l).mono Set.subset_union_left

/-- The adjacency conditions of `BinaryCotree.IsCotreeOf` at the inner nodes. -/
private def AdjacencyAlong (G : SimpleGraph V) (T : BinaryCotree V) : Prop :=
  ∀ t l r, node t l r ∈ T.nodes →
    Disjoint l.leaves r.leaves ∧ ∀ x ∈ l.leaves, ∀ y ∈ r.leaves, (G.Adj x y ↔ t = true)

/-- Under the adjacency conditions, each vertex at a leaf of `T` outside the leaves of a node of
`T` is adjacent to all of them or to none of them. -/
private lemma adj_all_or_none (G : SimpleGraph V) : ∀ T : BinaryCotree V, AdjacencyAlong G T →
    ∀ S ∈ T.nodes, ∀ y ∈ T.leaves, y ∉ S.leaves →
      (∀ x ∈ S.leaves, ¬ G.Adj y x) ∨ (∀ x ∈ S.leaves, G.Adj y x)
  | .leaf v, _, S, hS, y, hy, hyS => by
      simp only [nodes, Set.mem_singleton_iff] at hS
      subst hS
      exact absurd hy hyS
  | .node t l r, hT, S, hS, y, hy, hyS => by
      have hloc := hT t l r (self_mem_nodes _)
      have hl : AdjacencyAlong G l := fun t' l' r' h => hT t' l' r' (Or.inr (Or.inl h))
      have hr : AdjacencyAlong G r := fun t' l' r' h => hT t' l' r' (Or.inr (Or.inr h))
      simp only [nodes, Set.mem_insert_iff, Set.mem_union] at hS
      rcases hS with rfl | hS | hS
      · exact absurd hy hyS
      · rcases hy with hy | hy
        · exact adj_all_or_none G l hl S hS y hy hyS
        · cases t
          · exact Or.inl fun x hx h =>
              absurd ((hloc.2 x (leaves_subset_of_mem_nodes l hS hx) y hy).1 h.symm) (by simp)
          · exact Or.inr fun x hx =>
              ((hloc.2 x (leaves_subset_of_mem_nodes l hS hx) y hy).2 rfl).symm
      · rcases hy with hy | hy
        · cases t
          · exact Or.inl fun x hx h =>
              absurd ((hloc.2 y hy x (leaves_subset_of_mem_nodes r hS hx)).1 h) (by simp)
          · exact Or.inr fun x hx => (hloc.2 y hy x (leaves_subset_of_mem_nodes r hS hx)).2 rfl
        · exact adj_all_or_none G r hr S hS y hy hyS

/-- The edges `01`, `02`, `03` and `12` on the vertices `0, …, 4`, in both orientations. -/
private def cexEdges : List (Fin 5 × Fin 5) :=
  [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (1, 2), (2, 1)]

/-- The graph on `0, …, 4` with the edges `01`, `02`, `03` and `12`; vertex `4` is isolated. -/
private def cexGraph : SimpleGraph (Fin 5) where
  Adj x y := (x, y) ∈ cexEdges
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelCexGraphAdj : DecidableRel cexGraph.Adj :=
  fun x y => inferInstanceAs (Decidable ((x, y) ∈ cexEdges))

/-- The colors `(0, 1, 2, 1, 2)` of the vertices `0, …, 4`. -/
private def cexColors : Fin 5 → Fin 3 := ![0, 1, 2, 1, 2]

/-- The coloring `(0, 1, 2, 1, 2)` of `cexGraph`. -/
private def cexColoring : cexGraph.Coloring (Fin 3) :=
  Coloring.mk cexColors (by
    intro v w h
    revert h
    revert v w
    decide)

/-- A binary cotree of `cexGraph`: `((0 ∇ ((1 ∇ 2) ∪ 3)) ∪ 4)`, with `∇` for a join. -/
private def cexTree : BinaryCotree (Fin 5) :=
  node false (node true (leaf 0) (node false (node true (leaf 1) (leaf 2)) (leaf 3))) (leaf 4)

private lemma cexTree_isCotreeOf : cexTree.IsCotreeOf cexGraph := by
  refine ⟨?_, ?_⟩
  · ext v
    fin_cases v <;> simp [cexTree, leaves]
  · intro t l r h
    simp only [cexTree, nodes, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
      node.injEq, reduceCtorEq, or_false, false_or] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      refine ⟨?_, ?_⟩ <;>
      simp [leaves, Set.disjoint_left, cexGraph, cexEdges]

private lemma cexColoring_apply (v : Fin 5) : cexColoring v = cexColors v := rfl

private lemma not_isGreedy_cexColoring : ¬ IsGreedy cexColoring := by
  rintro ⟨rank, order, hinj, -, h⟩
  have e1 : cexColoring 1 = 1 := rfl
  have e2 : cexColoring 2 = 2 := rfl
  have e3 : cexColoring 3 = 1 := rfl
  have e4 : cexColoring 4 = 2 := rfl
  -- vertex `4`, of color `2`, has no neighbor, so no color is ranked below `2`
  have h41 : ¬ rank 1 < rank 2 := fun hlt => by
    obtain ⟨w, hw, -, -⟩ := h 4 1 ⟨1, e1⟩ (by rw [e4]; exact hlt)
    revert hw
    revert w
    decide
  -- vertex `3`, of color `1`, has the single neighbor `0`, of color `0`
  have h32 : ¬ rank 2 < rank 1 := fun hlt => by
    obtain ⟨w, hw, -, hc⟩ := h 3 2 ⟨2, e2⟩ (by rw [e3]; exact hlt)
    rw [cexColoring_apply] at hc
    revert hw hc
    revert w
    decide
  have : rank 1 = rank 2 := le_antisymm (not_lt.1 h32) (not_lt.1 h41)
  exact absurd (hinj ⟨1, e1⟩ ⟨2, e2⟩ this) (by decide)

-- The `Decidable` instance of this seven-premise statement over pairs of sets is too large for
-- the default instance-synthesis size limit.
set_option synthInstance.maxSize 2048 in
/-- For disjoint nonempty sets `L` and `R` of vertices of `cexGraph` with no edge between them,
such that `L`, `R` and `L ∪ R` are each seen entirely or not at all by every outside vertex, the
color sets of `L` and `R` are nested. -/
private lemma nested_colors : ∀ L R : Finset (Fin 5), L.Nonempty → R.Nonempty →
    (∀ x ∈ L, x ∉ R) → (∀ x ∈ L, ∀ y ∈ R, ¬ cexGraph.Adj x y) →
    (∀ y, y ∉ L → (∀ x ∈ L, ¬ cexGraph.Adj y x) ∨ (∀ x ∈ L, cexGraph.Adj y x)) →
    (∀ y, y ∉ R → (∀ x ∈ R, ¬ cexGraph.Adj y x) ∨ (∀ x ∈ R, cexGraph.Adj y x)) →
    (∀ y, y ∉ L ∪ R → (∀ x ∈ L ∪ R, ¬ cexGraph.Adj y x) ∨ (∀ x ∈ L ∪ R, cexGraph.Adj y x)) →
    (L.image cexColors ⊆ R.image cexColors ∨ R.image cexColors ⊆ L.image cexColors) := by
  decide +kernel

private lemma isHierarchicalAlong_cexColoring (T : BinaryCotree (Fin 5))
    (hT : T.IsCotreeOf cexGraph) : IsHierarchicalAlong cexColoring T := by
  classical
  have hmod := adj_all_or_none cexGraph T hT.2
  refine ⟨hT, fun l r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- at a join the color sets are disjoint, as the coloring is proper
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact cexColoring.valid ((hT.2 true l r h).2 x hx y hy |>.2 rfl) hxy.symm
  · have hl : l ∈ T.nodes := mem_nodes_trans T h (Or.inr (Or.inl (self_mem_nodes l)))
    have hr : r ∈ T.nodes := mem_nodes_trans T h (Or.inr (Or.inr (self_mem_nodes r)))
    have hc := hT.2 false l r h
    have key := nested_colors l.leaves.toFinset r.leaves.toFinset
      (by simpa using leaves_nonempty l) (by simpa using leaves_nonempty r)
      (fun x hx hxr => by
        simp only [Set.mem_toFinset] at hx hxr
        exact Set.disjoint_left.1 hc.1 hx hxr)
      (fun x hx y hy hxy => by
        simp only [Set.mem_toFinset] at hx hy
        exact absurd ((hc.2 x hx y hy).1 hxy) (by simp))
      (fun y hy => by
        simp only [Set.mem_toFinset] at hy ⊢
        exact hmod l hl y (by rw [hT.1]; trivial) hy)
      (fun y hy => by
        simp only [Set.mem_toFinset] at hy ⊢
        exact hmod r hr y (by rw [hT.1]; trivial) hy)
      (fun y hy => by
        simp only [Finset.mem_union, Set.mem_toFinset] at hy ⊢
        have := hmod (node false l r) h y (by rw [hT.1]; trivial) (by simpa [leaves] using hy)
        simpa [leaves] using this)
    rcases key with key | key
    · left
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1
        (key (Finset.mem_image_of_mem _ (by simpa using hx)))
      exact ⟨y, by simpa using hy, hxy⟩
    · right
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1
        (key (Finset.mem_image_of_mem _ (by simpa using hx)))
      exact ⟨y, by simpa using hy, hxy⟩

/-- **A coloring hierarchical along every binary cotree that is not greedy.** Let $G$ be the
simple graph on the vertices $0, \dots, 4$ whose edges are exactly $01$, $02$, $03$ and $12$ (vertex
$4$ is isolated), and let $\sigma$ be the coloring of $G$ that gives the vertices $0, \dots, 4$ the
colors $0, 1, 2, 1, 2$ out of $\{0, 1, 2\}$. Then $G$ has a binary cotree, $\sigma$ is
hierarchical along every binary cotree of $G$, and $\sigma$ is not greedy.

Here a binary cotree of $G$ is a rooted tree whose inner nodes have two children each and carry a
label, join or disjoint union, and whose leaves carry the vertices of $G$, each exactly once, such
that at every inner node the vertices below one child are all adjacent to those below the other
for a join and none of them is adjacent to any of those for a disjoint union. A coloring is
hierarchical along such a tree when, at every inner node, the color sets of the vertices below the
two children are disjoint for a join and one contains the other for a disjoint union. A coloring
$\sigma$ is greedy when its colors can be ranked and its vertices numbered so that each vertex has,
for every color of $\sigma$ ranked below its own, a neighbor of that color numbered before it.

Source: derived here. [D. I. Valdivia, M. Geiß, M. Hernández Rosales, P. F. Stadler and
M. Hellmuth, *Hierarchical and Modularly-Minimal Vertex Colorings* (Section 2, Lemma 2.4 and
Theorem 2.6, p. 4) (not read; unverified)][valdivia2020hierarchical] state that every greedy
coloring of a cograph is hierarchical along each of its binary cotrees, and Theorem 2.6 there
states this as an equivalence. -/
theorem exists_hierarchical_coloring_not_greedy :
    ∃ (G : SimpleGraph (Fin 5)) (σ : G.Coloring (Fin 3)),
      (∀ x y, G.Adj x y ↔
        s(x, y) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2)} : Finset (Sym2 (Fin 5)))) ∧
      (∀ v, σ v = ![0, 1, 2, 1, 2] v) ∧
      (∃ T : BinaryCotree (Fin 5), T.IsCotreeOf G) ∧
        (∀ T : BinaryCotree (Fin 5), T.IsCotreeOf G → IsHierarchicalAlong σ T) ∧ ¬ IsGreedy σ :=
  ⟨cexGraph, cexColoring, by decide, fun _ => rfl, ⟨cexTree, cexTree_isCotreeOf⟩,
    isHierarchicalAlong_cexColoring, not_isGreedy_cexColoring⟩

end Counterexample

end Domains.Biology.Phylogenetics.HierarchicalColorings
