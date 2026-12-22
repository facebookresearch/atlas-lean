/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

/-!
# Labellable phylogenetic networks and their covers

A rooted phylogenetic network on the leaves $1, \dots, n$ is a finite directed graph without
directed cycles in which exactly one vertex, the root, has no incoming arc, and whose vertices
without children are $n$ leaves, each with one parent, labelled $1, \dots, n$. It is
*labellable* when no two non-leaf vertices have the same set of children. Its non-root non-leaf
vertices are labelled $n + 1, \dots, m$ one at a time, each label going to a vertex whose
children are all labelled and whose set of children labels is minimal for a relation $\prec$ on
finite sets of integers; the sets of children labels of the non-leaf vertices, the root
included, form the network's *cover*. Read in the other direction, the *labelling order* lists a
cover so that its $i$-th set is the set of children of the vertex labelled $n + i$.

This file sets up these objects, together with the classes of networks that Francis, Marchei and
Steel characterize through covers: tree-based networks and their support trees, binary networks
with the fences and crowns of a reduced cover, tree-child, tree-sibling, normal and spinal
networks. The characterizations themselves are stated in
`WantedExt.Biology.Phylogenetics.LabellableNetworkCoversWanted`.

## Main definitions

* `Network`, `Network.IsNetwork`, `Network.IsLabellable`: rooted phylogenetic networks on the
  leaves $1, \dots, n$, and labellable ones.
* `Precedes`: the relation $A \prec B$ on finite sets of integers.
* `Network.childLabels`, `Network.IsLabelling`, `Network.cover`: the labelling of a network and
  its cover.
* `IsCover`, `IsExpanding`, `occurrences`, `IsLabellingOrder`, `labelOf`: covers of
  $\{1, \dots, m\}$, expanding covers, the number of sets containing an integer, the labelling
  order of a cover and the labels it gives to the sets.
* `FullyEmbeds`, `FullEmbedding`: partitions fully embedded in a cover.
* `Network.IsSupportTree`, `Network.IsTreeBased`, `Network.IsBinary`: support trees, tree-based
  and binary networks.
* `ReductionStep`, `IsSingletonReduction`, `reducedOccurrences`, `IsFence`, `IsCrown`, `fences`,
  `crowns`, `fenceLength`: the reduced cover $\mathcal C_1$ of a cover, its fences and crowns.
* `Network.IsReticulation`, `Network.IsTreeVertex`, `Network.IsTreeChild`,
  `Network.IsTreeSibling`, `Network.HasShortcut`, `Network.IsNormal`, `Network.IsSpinal`: the
  classes of networks.
* `IsBacktrack`: backtracks in a cover listed in labelling order.

## Implementation notes

Vertices form a type, finite wherever networks are used, and arcs a `Digraph`, so a network has
no parallel arcs. The leaves are given by a map from $\mathbb N$ whose values at $1, \dots, n$
matter. A labelling is a map from vertices to $\mathbb N$ whose value at the root plays no role.
The cover is a finite set of finite sets, so two vertices with the same set of children labels
contribute a single set. The reduced cover $\mathcal C_1$ is kept as the family of reduced sets
indexed by the sets of the original cover, so that two sets that become equal are still counted
twice.

The relation $\prec$ is not transitive: $\{1, 4\} \prec \{1, 2, 4\} \prec \{1, 3\} \prec \{1, 4\}$
(checked in the tests), so the family of these three sets has no $\prec$-minimal member.
`Network.IsLabelling` and `IsLabellingOrder` are therefore predicates, satisfied by the
labellings and listings that the procedures produce whenever they can choose at every step.

## References

* [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
  expanding covers*][francis2023covers]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.LabellableNetworks

/-! ### Networks and their labellings -/

/-- **A rooted directed graph with labelled leaves.** A directed graph $G$ on a type $V$ of
vertices (finite wherever networks are used), a vertex $\rho$ called the root, and a map
$i \mapsto \lambda(i)$ from the natural numbers to the vertices, whose values at $1, \dots, n$ are
the leaves labelled $1, \dots, n$ when it is a phylogenetic network on $n$ leaves.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
structure Network (V : Type*) where
  /-- The arcs of a network: a relation $G$ on its vertices, with an arc $u \to v$ exactly when
  $G$ relates $u$ to $v$. -/
  G : Digraph V
  /-- The root $\rho$ of a network, one of its vertices. -/
  root : V
  /-- The leaves of a network: for a natural number $i$, the vertex $\lambda(i)$, which is the
  leaf labelled $i$ when $1 \le i \le n$ for a network on $n$ leaves. -/
  leaf : ℕ → V

namespace Network

variable {V : Type*} [Fintype V]

/-- **A rooted phylogenetic network on the leaves $1, \dots, n$.** A network $N$ with arcs $G$ on
the vertex set $V$ (taken finite where networks are used), root $\rho$ and leaves
$\lambda(1), \dots, \lambda(n)$ is a rooted phylogenetic network on $n$ leaves when $G$ has no
directed cycle, $\rho$ has no parent while every other vertex has at least one, the vertices
$\lambda(1), \dots, \lambda(n)$ are distinct, the vertices without children are exactly
$\lambda(1), \dots, \lambda(n)$, and each of these has exactly one parent. Vertices of in-degree
and out-degree both $1$, or both larger than $1$, are allowed.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def IsNetwork (n : ℕ) (N : Network V) : Prop :=
  N.G.IsAcyclic ∧ (∀ u, ¬ N.G.Adj u N.root) ∧ (∀ v, v ≠ N.root → ∃ u, N.G.Adj u v) ∧
    (∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, N.leaf i = N.leaf j → i = j) ∧
    (∀ v, (∀ w, ¬ N.G.Adj v w) ↔ ∃ i ∈ Finset.Icc 1 n, N.leaf i = v) ∧
    ∀ i ∈ Finset.Icc 1 n, ∃! u, N.G.Adj u (N.leaf i)

/-- **Labellable networks.** A network is labellable when no two distinct vertices that have
children have the same set of children.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def IsLabellable (N : Network V) : Prop :=
  ∀ u v, (∃ w, N.G.Adj u w) → (∃ w, N.G.Adj v w) → (∀ w, N.G.Adj u w ↔ N.G.Adj v w) → u = v

variable (N : Network V) [DecidableRel N.G.Adj]

/-- **The set of children labels of a vertex.** For a network $N$ with arcs $G$, a labelling
$\ell$ of its vertices by natural numbers and a vertex $v$, the set
$\{\ell(w) : v \to w \text{ is an arc of } G\}$ of the labels of the children of $v$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def childLabels (ℓ : V → ℕ) (v : V) : Finset ℕ :=
  (Finset.univ.filter (N.G.Adj v)).image ℓ

end Network

/-- **The relation $\prec$ on finite sets of integers.** For finite sets $A$ and $B$ of natural
numbers, $A \prec B$ when $A$ is a proper subset of $B$, or when $B \setminus A$ is nonempty and
the least element of $A \setminus B$ is smaller than the least element of $B \setminus A$ (in
particular $A \setminus B$ is then nonempty).

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def Precedes (A B : Finset ℕ) : Prop :=
  A ⊂ B ∨ ((B \ A).Nonempty ∧ (A \ B).min < (B \ A).min)

instance instDecidableRelPrecedes : DecidableRel Precedes := fun A B => by
  unfold Precedes; infer_instance

namespace Network

variable {V : Type*} [Fintype V] (N : Network V) [DecidableRel N.G.Adj]

/-- **Labellings of a network.** Let $N$ be a network on the finite vertex set $V$
with root $\rho$, arcs $G$ and leaves $\lambda(1), \dots, \lambda(n)$, and let $m = |V| - 1$ be
its number of non-root vertices. A map $\ell$ from $V$ to the natural numbers is a labelling of
$N$ when $\ell(\lambda(i)) = i$ for $1 \le i \le n$; $\ell$ is injective on the non-root vertices,
with values in $\{1, \dots, m\}$; every child of a non-root vertex has a smaller label than that
vertex; and the label $n + i$ goes to a vertex $v$ whose set of children labels is
$\prec$-minimal among the non-root vertices $w$ not yet labelled (those with
$\ell(w) \ge \ell(v)$) whose children are all labelled (all their labels are smaller than
$\ell(v)$): no such $w$ has a set of children labels $\prec$ that of $v$. The value of $\ell$ at
$\rho$ plays no role. Here $A \prec B$, for finite sets $A$ and $B$ of natural numbers, means
that $A$ is a proper subset of $B$, or that $B \setminus A$ is nonempty and
$\min(A \setminus B) < \min(B \setminus A)$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2, Definition 2.4)][francis2023covers]. -/
def IsLabelling (n : ℕ) (ℓ : V → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, ℓ (N.leaf i) = i) ∧
    (∀ u v, u ≠ N.root → v ≠ N.root → ℓ u = ℓ v → u = v) ∧
    (∀ v, v ≠ N.root → ℓ v ∈ Finset.Icc 1 (Fintype.card V - 1)) ∧
    (∀ v w, v ≠ N.root → N.G.Adj v w → ℓ w < ℓ v) ∧
    ∀ v w, v ≠ N.root → w ≠ N.root → n < ℓ v → ℓ v ≤ ℓ w → (∀ c, N.G.Adj w c → ℓ c < ℓ v) →
      ¬ Precedes (N.childLabels ℓ w) (N.childLabels ℓ v)

/-- **The cover of a labelled network.** For a network $N$ with arcs $G$ and a labelling $\ell$
of its vertices, the family of the sets of children labels
$\{\ell(w) : v \to w \text{ is an arc of } G\}$ of the vertices $v$ that have children, the root
included.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def cover (ℓ : V → ℕ) : Finset (Finset ℕ) :=
  (Finset.univ.filter fun v => ∃ w, N.G.Adj v w).image (N.childLabels ℓ)

end Network

/-! ### Covers -/

/-- **Covers.** A family $\mathcal C$ of finite sets of natural numbers is a cover of
$\{1, \dots, m\}$ when every set of $\mathcal C$ is a nonempty subset of $\{1, \dots, m\}$ and the
union of the sets of $\mathcal C$ is $\{1, \dots, m\}$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def IsCover (m : ℕ) (C : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ C, A.Nonempty ∧ A ⊆ Finset.Icc 1 m) ∧ C.sup id = Finset.Icc 1 m

/-- **The number of sets of a family containing an integer.** For a family $\mathcal C$ of finite
sets of natural numbers and a natural number $x$, the number of sets of $\mathcal C$ that contain
$x$. The integer $x$ is repeated (a reticulation) when this number is at least $2$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2, Table 1)][francis2023covers]. -/
def occurrences (C : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (C.filter (x ∈ ·)).card

/-- **Expanding covers.** A cover $\mathcal C$ of $\{1, \dots, m\}$ is expanding when, with
$n = m - |\mathcal C| + 1$ (read as $0$ if $|\mathcal C| > m + 1$), no element of
$\{1, \dots, n\}$ lies in two sets of $\mathcal C$, and for each $i = 1, \dots, |\mathcal C|$ at
least $i$ sets of $\mathcal C$ are contained in $\{1, \dots, n + i - 1\}$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (Definition 2.1)][francis2023covers]. -/
def IsExpanding (m : ℕ) (C : Finset (Finset ℕ)) : Prop :=
  IsCover m C ∧ (∀ x ∈ Finset.Icc 1 (m + 1 - C.card), occurrences C x ≤ 1) ∧
    ∀ i ∈ Finset.Icc 1 C.card, i ≤ (C.filter (· ⊆ Finset.Icc 1 (m + 1 - C.card + i - 1))).card

/-- **The labelling order of a cover.** For a family $\mathcal C$ of finite sets of natural
numbers and $n = m - |\mathcal C| + 1$ (read as $0$ if $|\mathcal C| > m + 1$), a list
$C_1, \dots, C_k$ is a labelling order of $\mathcal C$ when it lists every set of $\mathcal C$
exactly once and, for each $i$, the set $C_i$ is contained in $\{1, \dots, n + i - 1\}$ and is
$\prec$-minimal among the sets of $\mathcal C$ not among $C_1, \dots, C_{i-1}$ that are contained
in $\{1, \dots, n + i - 1\}$: none of those sets is $\prec C_i$. Here $A \prec B$, for finite sets
$A$ and $B$ of natural numbers, means that $A$ is a proper subset of $B$, or that $B \setminus A$
is nonempty and $\min(A \setminus B) < \min(B \setminus A)$.

Source: the labelling order of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes
through the lens of expanding covers* (Definition 2.4)][francis2023covers], which is defined there
for expanding covers. -/
def IsLabellingOrder (m : ℕ) (C : Finset (Finset ℕ)) (L : List (Finset ℕ)) : Prop :=
  L.Nodup ∧ L.toFinset = C ∧
    ∀ i (hi : i < L.length), L[i] ⊆ Finset.Icc 1 (m + 1 - C.card + i) ∧
      ∀ B ∈ C, B ∉ L.take i → B ⊆ Finset.Icc 1 (m + 1 - C.card + i) → ¬ Precedes B L[i]

/-- **The label of a set in a labelling order.** For a family $\mathcal C$ of finite sets of
natural numbers listed as $C_1, \dots, C_k$, and $n = m - |\mathcal C| + 1$ (read as $0$ if
$|\mathcal C| > m + 1$), the label of $C_i$ is $n + i$ when $i < k$; the last set $C_k$, whose
label is the root $\rho$, and sets not in the list get no integer label.

Source: the labels of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through
the lens of expanding covers* (§2, after Definition 2.4)][francis2023covers], which are defined
there for an expanding cover listed in labelling order. -/
def labelOf (m : ℕ) (C : Finset (Finset ℕ)) (L : List (Finset ℕ)) (A : Finset ℕ) : Option ℕ :=
  if L.idxOf A + 1 < L.length then some (m + 1 - C.card + L.idxOf A + 1) else none

/-- **Backtracks.** Let $\mathcal C$ be a family of finite sets of natural numbers listed as
$C_1, \dots, C_k$, let $n = m - |\mathcal C| + 1$ (read as $0$ if $|\mathcal C| > m + 1$), and
give $C_i$ the integer label $n + i$ for $i < k$ (the last set $C_k$ and sets not in the list get
none). A backtrack for an integer $x$ is a nonempty list $S_1, \dots, S_t$ of sets of
$\mathcal C$ such that the integer label of some set of $\mathcal C$ containing $x$ lies in
$S_1$, and $S_j$ has an integer label lying in $S_{j+1}$ for each $j < t$.

Source: the backtracks of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes
through the lens of expanding covers* (Definition 4.2)][francis2023covers], which are defined
there for an expanding cover listed in labelling order. -/
def IsBacktrack (m : ℕ) (C : Finset (Finset ℕ)) (L : List (Finset ℕ)) (x : ℕ)
    (S : List (Finset ℕ)) : Prop :=
  (∀ B ∈ S, B ∈ C) ∧ (∃ S₁ ∈ S.head?, ∃ A ∈ C, x ∈ A ∧ ∃ k ∈ labelOf m C L A, k ∈ S₁) ∧
    S.IsChain fun B B' => ∃ k ∈ labelOf m C L B, k ∈ B'

/-! ### Tree-based networks -/

/-- **Fully embedded partitions.** A partition $\pi$ of $\{1, \dots, m\}$ fully embeds in a
family $\mathcal C$ of finite sets when some injective map sends each block $A$ of $\pi$ to a set
$A'$ of $\mathcal C$ with $A \subseteq A'$, and $\pi$ has as many blocks as $\mathcal C$ has
sets.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§3)][francis2023covers]. -/
def FullyEmbeds {m : ℕ} (π : Finpartition (Finset.Icc 1 m)) (C : Finset (Finset ℕ)) : Prop :=
  (∃ f : π.parts → C, Function.Injective f ∧ ∀ A : π.parts, (A : Finset ℕ) ⊆ (f A : Finset ℕ)) ∧
    π.parts.card = C.card

/-- **Full embeddings of partitions in a cover.** For a family $\mathcal C$ of finite sets, the
pairs $(\pi, f)$ of a partition $\pi$ of $\{1, \dots, m\}$ with as many blocks as $\mathcal C$
has sets and an injective map $f$ from the blocks of $\pi$ to the sets of $\mathcal C$ with
$A \subseteq f(A)$ for every block $A$. A partition may embed in several ways, each a different
pair.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§3, Corollary 3.3)][francis2023covers]. -/
def FullEmbedding (m : ℕ) (C : Finset (Finset ℕ)) : Type :=
  Σ π : Finpartition (Finset.Icc 1 m),
    {f : π.parts → C // Function.Injective f ∧ (∀ A : π.parts, (A : Finset ℕ) ⊆ (f A : Finset ℕ)) ∧
      π.parts.card = C.card}

namespace Network

variable {V : Type*} [Fintype V]

/-- **Support trees.** For a network $N$ with arcs $G$ and root $\rho$, a support tree is a
directed graph $T$ on the vertices of $N$ whose arcs are arcs of $G$, which is a rooted tree with
root $\rho$ spanning all vertices (no arc enters $\rho$, every other vertex has exactly one
parent, every vertex is reachable from $\rho$, and there is no directed cycle), and whose leaves
are those of $N$: every vertex with a child in $G$ has a child in $T$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§3)][francis2023covers]. -/
def IsSupportTree (N : Network V) (T : Digraph V) : Prop :=
  (∀ u v, T.Adj u v → N.G.Adj u v) ∧ T.IsRootedTree N.root ∧
    ∀ v, (∃ w, N.G.Adj v w) → ∃ w, T.Adj v w

/-- **The support trees of a network**, as a type: the directed graphs $T$ that are support trees
of the network $N$, that is, spanning rooted trees with root that of $N$, made of arcs of $N$,
whose leaves are the leaves of $N$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§3)][francis2023covers]. -/
abbrev SupportTree (N : Network V) : Type _ :=
  {T : Digraph V // N.IsSupportTree T}

/-- **Tree-based networks.** A network is tree-based when it has a support tree: a spanning tree
made of its arcs, rooted at its root, whose leaves are its leaves. It is then obtained from that
tree by adding arcs.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§3)][francis2023covers]. -/
def IsTreeBased (N : Network V) : Prop :=
  ∃ T, N.IsSupportTree T

/-- **Binary networks.** A network with arcs $G$ is binary when every vertex has at most two
parents and at most two children.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def IsBinary (N : Network V) [DecidableRel N.G.Adj] : Prop :=
  ∀ v, (Finset.univ.filter fun u => N.G.Adj u v).card ≤ 2 ∧
    (Finset.univ.filter (N.G.Adj v)).card ≤ 2

end Network

/-! ### The reduced cover, fences and crowns -/

/-- **A step of the singleton reduction.** For a family $\mathcal C$ of finite sets of natural
numbers and families $g$, $g'$ of sets indexed by the sets of $\mathcal C$, a step takes a set
$B$ of $\mathcal C$ with $g(B) = \{a\}$ a singleton whose integer $a$ lies in $g(B')$ for some
other set $B'$ of $\mathcal C$, and deletes $a$ from $g(B')$ for every set $B' \ne B$ of
$\mathcal C$: $g'(B') = g(B') \setminus \{a\}$ for those $B'$, and $g'$ agrees with $g$
elsewhere.

Source: the reduction of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes
through the lens of expanding covers* (§3.1)][francis2023covers], which is defined there for the
cover of a binary tree-based network. -/
def ReductionStep (C : Finset (Finset ℕ)) (g g' : Finset ℕ → Finset ℕ) : Prop :=
  ∃ B ∈ C, ∃ a, g B = {a} ∧ (∃ B' ∈ C, B' ≠ B ∧ a ∈ g B') ∧
    g' = fun B' => if B' ∈ C ∧ B' ≠ B then (g B').erase a else g B'

/-- **The reduced cover $\mathcal C_1$.** For a family $\mathcal C$ of finite sets of natural
numbers, a family $g$ of sets indexed by the sets of $\mathcal C$ is a result of the singleton
reduction when it is obtained from $\mathcal C$ itself (each set indexing itself) by finitely
many reduction steps, each taking a set $B$ of $\mathcal C$ whose current set is a singleton
$\{a\}$ with $a$ in the current set of another member of $\mathcal C$ and deleting $a$ from the
current sets of all members other than $B$, and no further step applies to it: no set $g(B)$ is
a singleton $\{a\}$ with $a$ in some $g(B')$, $B' \ne B$.

Source: the reduced cover $\mathcal C_1$ of [A. Francis, D. Marchei and M. Steel, *Phylogenetic
network classes through the lens of expanding covers* (§3.1)][francis2023covers], which is defined
there for the cover of a binary tree-based network. -/
def IsSingletonReduction (C : Finset (Finset ℕ)) (g : Finset ℕ → Finset ℕ) : Prop :=
  Relation.ReflTransGen (ReductionStep C) id g ∧ ∀ g', ¬ ReductionStep C g g'

/-- **The number of sets of an indexed family containing an integer.** For a family
$\mathcal C$ of finite sets of natural numbers, a family $g$ of sets indexed by the sets of
$\mathcal C$, and a natural number $x$, the number of sets $B$ of $\mathcal C$ with
$x \in g(B)$.

Source: the numbers of appearances in the reduced cover of [A. Francis, D. Marchei and M. Steel,
*Phylogenetic network classes through the lens of expanding covers* (§3.1)][francis2023covers],
which are counted there for the reduced cover of a binary tree-based network. -/
def reducedOccurrences (C : Finset (Finset ℕ)) (g : Finset ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  (C.filter fun B => x ∈ g B).card

/-- **Fences.** For a family $\mathcal C$ of finite sets of natural numbers and a family $g$ of
sets indexed by the sets of $\mathcal C$, a collection $S$ of sets of $\mathcal C$ is a fence when
it consists of distinct sets $B_0, \dots, B_t$, $t \ge 1$, with two-element sets
$g(B_j) = \{a_j, a_{j+1}\}$ for $j = 0, \dots, t$, such that $a_1, \dots, a_t$ each lie in
exactly two sets $g(B)$, $B \in \mathcal C$, and $a_0 \ne a_{t+1}$ each lie in exactly one.

Source: the fences of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through
the lens of expanding covers* (§3.1, Equation (1))][francis2023covers], which are defined there for
the reduced cover of a binary tree-based network. -/
def IsFence (C : Finset (Finset ℕ)) (g : Finset ℕ → Finset ℕ) (S : Finset (Finset ℕ)) : Prop :=
  ∃ t, 1 ≤ t ∧ ∃ (a : ℕ → ℕ) (B : ℕ → Finset ℕ),
    (∀ j ≤ t, B j ∈ C ∧ a j ≠ a (j + 1) ∧ g (B j) = {a j, a (j + 1)}) ∧
    Set.InjOn B (Set.Iic t) ∧ S = (Finset.range (t + 1)).image B ∧
    (∀ j ∈ Finset.Icc 1 t, reducedOccurrences C g (a j) = 2) ∧ a 0 ≠ a (t + 1) ∧
    reducedOccurrences C g (a 0) = 1 ∧ reducedOccurrences C g (a (t + 1)) = 1

/-- **Crowns.** For a family $\mathcal C$ of finite sets of natural numbers and a family $g$ of
sets indexed by the sets of $\mathcal C$, a collection $S$ of sets of $\mathcal C$ is a crown when
it consists of distinct sets $B_0, \dots, B_t$, $t \ge 2$, with two-element sets
$g(B_j) = \{a_j, a_{j+1}\}$ for $j = 0, \dots, t$, where $a_{t+1} = a_0$, such that
$a_0, \dots, a_t$ each lie in exactly two sets $g(B)$, $B \in \mathcal C$.

Source: the crowns of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through
the lens of expanding covers* (§3.1, Equation (2))][francis2023covers], which are defined there for
the reduced cover of a binary tree-based network. -/
def IsCrown (C : Finset (Finset ℕ)) (g : Finset ℕ → Finset ℕ) (S : Finset (Finset ℕ)) : Prop :=
  ∃ t, 2 ≤ t ∧ ∃ (a : ℕ → ℕ) (B : ℕ → Finset ℕ), a (t + 1) = a 0 ∧
    (∀ j ≤ t, B j ∈ C ∧ a j ≠ a (j + 1) ∧ g (B j) = {a j, a (j + 1)}) ∧
    Set.InjOn B (Set.Iic t) ∧ S = (Finset.range (t + 1)).image B ∧
    ∀ j ≤ t, reducedOccurrences C g (a j) = 2

open Classical in
/-- **The fences of a reduced cover.** For a family $\mathcal C$ of finite sets of natural numbers
and a family $g$ of sets indexed by the sets of $\mathcal C$, the collections of sets of
$\mathcal C$ that are fences: distinct sets $B_0, \dots, B_t$, $t \ge 1$, with
$g(B_j) = \{a_j, a_{j+1}\}$ two-element sets, $a_1, \dots, a_t$ each in exactly two sets
$g(B)$, $B \in \mathcal C$, and $a_0 \ne a_{t+1}$ each in exactly one.

Source: the fences of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through
the lens of expanding covers* (§3.1)][francis2023covers], which are defined there for the reduced
cover of a binary tree-based network. -/
noncomputable def fences (C : Finset (Finset ℕ)) (g : Finset ℕ → Finset ℕ) :
    Finset (Finset (Finset ℕ)) :=
  C.powerset.filter (IsFence C g)

open Classical in
/-- **The crowns of a reduced cover.** For a family $\mathcal C$ of finite sets of natural numbers
and a family $g$ of sets indexed by the sets of $\mathcal C$, the collections of sets of
$\mathcal C$ that are crowns: distinct sets $B_0, \dots, B_t$, $t \ge 2$, with
$g(B_j) = \{a_j, a_{j+1}\}$ two-element sets, where $a_{t+1} = a_0$, and $a_0, \dots, a_t$ each
in exactly two sets $g(B)$, $B \in \mathcal C$.

Source: the crowns of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through
the lens of expanding covers* (§3.1)][francis2023covers], which are defined there for the reduced
cover of a binary tree-based network. -/
noncomputable def crowns (C : Finset (Finset ℕ)) (g : Finset ℕ → Finset ℕ) :
    Finset (Finset (Finset ℕ)) :=
  C.powerset.filter (IsCrown C g)

/-- **The length of a fence.** For a collection $f$ of sets, $r(f) = |f| - 1$; for a fence made
of the $t + 1$ sets $\{a_0, a_1\}, \dots, \{a_t, a_{t+1}\}$ this is $t$, the number of its
repeated integers $a_1, \dots, a_t$.

Source: the length $r(f)$ of [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes
through the lens of expanding covers* (§3.1)][francis2023covers], which is defined there for the
fences of the reduced cover of a binary tree-based network. -/
def fenceLength (f : Finset (Finset ℕ)) : ℕ :=
  f.card - 1

/-! ### Tree-child, tree-sibling, normal and spinal networks -/

namespace Network

variable {V : Type*} [Fintype V]

/-- **Reticulations.** A vertex of a network with arcs $G$ is a reticulation when it has at least
two parents.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def IsReticulation (N : Network V) (v : V) : Prop :=
  ∃ u u', u ≠ u' ∧ N.G.Adj u v ∧ N.G.Adj u' v

/-- **Tree vertices.** A vertex of a network with arcs $G$ is a tree vertex when it has exactly
one parent.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§2)][francis2023covers]. -/
def IsTreeVertex (N : Network V) (v : V) : Prop :=
  ∃! u, N.G.Adj u v

/-- **Tree-child networks.** A network with arcs $G$ is tree-child when every vertex with a child
has a child that is not a reticulation.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§4)][francis2023covers]. -/
def IsTreeChild (N : Network V) : Prop :=
  ∀ v, (∃ w, N.G.Adj v w) → ∃ w, N.G.Adj v w ∧ ¬ N.IsReticulation w

/-- **Tree-sibling networks.** A network with arcs $G$ is tree-sibling when every reticulation
$v$ shares a parent with a tree vertex: some parent of $v$ also has, as a child, a vertex with
exactly one parent.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (Definition 6.1)][francis2023covers]. -/
def IsTreeSibling (N : Network V) : Prop :=
  ∀ v, N.IsReticulation v → ∃ p w, N.G.Adj p v ∧ N.G.Adj p w ∧ N.IsTreeVertex w

/-- **Shortcuts.** A network with arcs $G$ has a shortcut when some arc $u \to v$ is bypassed by
a longer directed path from $u$ to $v$: an arc $u \to w$ followed by a directed path of positive
length from $w$ to $v$.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§5)][francis2023covers]. -/
def HasShortcut (N : Network V) : Prop :=
  ∃ u v w, N.G.Adj u v ∧ N.G.Adj u w ∧ Relation.TransGen N.G.Adj w v

/-- **Normal networks.** A network is normal when it is tree-child (every vertex with a child has
a child that is not a reticulation) and has no shortcut (no arc $u \to v$ bypassed by a longer
directed path from $u$ to $v$).

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§5)][francis2023covers]. -/
def IsNormal (N : Network V) : Prop :=
  N.IsTreeChild ∧ ¬ N.HasShortcut

/-- **Spinal networks.** A network with arcs $G$ and root $\rho$ is spinal when it has a spine: a
directed path without repeated vertices from $\rho$ to a vertex without children that passes
through every vertex with a child.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (§8)][francis2023covers]. -/
def IsSpinal (N : Network V) : Prop :=
  ∃ p ∈ N.G.paths, p.head? = some N.root ∧ (∃ x ∈ p.getLast?, ∀ w, ¬ N.G.Adj x w) ∧
    ∀ v, (∃ w, N.G.Adj v w) → v ∈ p

end Network

end Domains.Biology.Phylogenetics.LabellableNetworks
