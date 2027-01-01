/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.Phylogenetics.LeafAddedCherryPicking
public import Domains.Biology.Phylogenetics.TreeChildHybridizationDefs

/-!
# Hybridisation numbers of sets of phylogenetic trees by cherry picking

Let $X$ be a nonempty finite set and $\mathcal P$ a nonempty finite set of rooted phylogenetic
$X$-trees, not necessarily binary. A phylogenetic network on $X$ displays a tree when, up to
suppressing vertices with one parent and one child, a binary refinement of the tree can be obtained
from the network by deleting edges, leaves outside the tree and the vertices left without children.
The hybridisation number of a network $N$ with root $\rho$ is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, and $h(\mathcal P)$ and $h_{\mathrm{tc}}(\mathcal P)$ are
the least values of $h(N)$ over the phylogenetic networks and over the tree-child networks on $X$
that display every tree of $\mathcal P$. For $|X| \ge 2$, Linz and Semple show that

$$h_{\mathrm{tc}}(\mathcal P) = s(\mathcal P), \qquad h(\mathcal P) = s_+(\mathcal P),$$

where $s(\mathcal P)$ and $s_+(\mathcal P)$ are the least weights of a cherry-picking sequence and
of a leaf-added cherry-picking sequence of $\mathcal P$ (not read; unverified). They also bound the
number of auxiliary leaves needed, show that $s_+(\mathcal P) < s(\mathcal P)$ for some sets, that
every set of trees is displayed by a tree-child network, and that deciding
$h_{\mathrm{tc}}(\mathcal P) \le k$ is NP-complete (not read; unverified). The definitions these
statements use are in `Domains.Biology.Phylogenetics.LeafAddedCherryPicking` and
`Domains.Biology.Phylogenetics.TreeChildHybridizationDefs`.

## Main statements

* `treeChildHybridizationNumber_eq_cherryPickingNumber`: $h_{\mathrm{tc}}(\mathcal P) =
  s(\mathcal P)$;
* `hybridizationNumber_eq_leafAddedCherryPickingNumber`: $h(\mathcal P) = s_+(\mathcal P)$;
* `exists_attachLeaves_hybridizationNumber_eq_treeChildHybridizationNumber`: at most
  $h_{\mathrm{tc}}(\mathcal P)$ auxiliary leaves turn $h(\mathcal P)$ into a tree-child
  hybridisation number;
* `leafAddedCherryPickingNumber_le_and_exists_lt`: $s_+(\mathcal P) \le s(\mathcal P)$, with strict
  inequality for some $\mathcal P$;
* `exists_treeChild_displays_all_binary`, `exists_treeChild_displaysTree`: a tree-child network
  displaying all binary phylogenetic trees on $n \ge 2$ leaves, and one displaying any given set
  of trees;
* `minimumTreeChildHybridization_mem_NP` and
  `satDec_polyManyOneRed_minimumTreeChildHybridization`: the two halves of the NP-completeness of
  MINIMUM TREE-CHILD HYBRIDISATION, as `WantedExt/README.md` records NP-completeness.

## Implementation notes

The minima $h_{\mathrm{tc}}(\mathcal P)$, $h(\mathcal P)$, $s(\mathcal P)$ and $s_+(\mathcal P)$ are
least elements (`IsLeast`) of sets of values. The two characterisations and the bound on auxiliary
leaves assert that the minima they use exist; the comparison of $s_+(\mathcal P)$ with
$s(\mathcal P)$ assumes that both exist, and only its example of a strict inequality asserts that
they do.

Scope: the statements about $s(\mathcal P)$ and $s_+(\mathcal P)$ take $\mathcal P$ nonempty, as
the ATLAS roadmap page *Hybridisation number equals the minimum weight of a leaf-added
cherry-picking sequence* does: for the empty set every sequence $(x, -)$ with $x \in X$ is a
cherry-picking sequence, of weight $1 - |X| < 0$, while the least hybridisation number is $0$. They
take $|X| \ge 2$, as Linz and Semple's Section 2 does where it defines cherry picking (p. 9)
(not read; unverified). MINIMUM TREE-CHILD HYBRIDISATION takes a bound $k \ge 1$, the positive
integer of the decision problem of their Section 1 (not read; unverified), as the page does:
instances with bound $0$ are malformed and rejected, whatever their trees.

A network on $t$ taxa carries the taxa $0, \dots, t - 1$, and the auxiliary leaves of
`exists_attachLeaves_hybridizationNumber_eq_treeChildHybridizationNumber` are $n, \dots, n + m - 1$.

## References

* [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
  hybridisation number for a set of phylogenies* (§1, §2 and §4)][linz2019attaching]
  (not read; unverified)
-/

public section

namespace WantedExt.Biology.Phylogenetics.LeafAddedCherryPickingWanted

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open Domains.Biology.Phylogenetics.LeafAddedCherryPicking
open WantedExt.Biology.TreeChildHybridizationWanted (Network IsNetwork TreeChild Displays)

/-! ### The characterisations -/

/-- **The tree-child hybridisation number is the least weight of a cherry-picking sequence.** Let
$X = \{0, \dots, n - 1\}$ with $n \ge 2$ and $\mathcal P$ a nonempty finite set of rooted
phylogenetic $X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex
other than a leaf has at least two children), each given by its family of clusters, the sets of
leaves below its vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of
them nested or disjoint. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel
edges whose root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree
$1$ and are labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree
$2$ or in-degree at least $2$ and out-degree $1$. It is tree-child when every vertex with a child
has a child of in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary refinement
of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of $T$ is a cluster) embeds in
it, the edges of the refinement going to directed paths without common edges and its leaves to the
leaves with the same labels. Its hybridisation number is $h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$,
where $\rho$ is its root and $d^-(v)$ the in-degree of a vertex $v$. A cherry-picking sequence of
$\mathcal P$ is a sequence $(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ with entries in $X$ and
$x_i \ne y_j$ for all $1 \le i < j \le s$ such that cherry picking the pairs in this order from each
tree of $\mathcal P$ leaves the family whose only cluster is $\{x_{s+1}\}$, where cherry picking
$(x, y)$ replaces a tree by the family of the nonempty sets $C \setminus \{x\}$ for its clusters $C$
when $\{x, y\}$ is a cherry (two distinct elements $x$ and $y$ whose singletons are clusters, every
other cluster containing both or neither), and does nothing otherwise; its weight is $s + 1 - |X|$.

Then the least value $h_{\mathrm{tc}}(\mathcal P)$ of $h(N)$ over the tree-child networks $N$ on $X$
that display every tree of $\mathcal P$ and the least weight $s(\mathcal P)$ of a cherry-picking
sequence of $\mathcal P$ both exist, and

$$h_{\mathrm{tc}}(\mathcal P) = s(\mathcal P).$$

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Theorem 2.1)][linz2019attaching]
(not read; unverified). -/
public theorem_wanted treeChildHybridizationNumber_eq_cherryPickingNumber (n : ℕ) (hn : 2 ≤ n)
    (P : Finset (Finset (Finset ℕ))) (hP : P.Nonempty)
    (hT : ∀ T ∈ P, IsHierarchy (Finset.range n) T) :
    ∃ m : ℕ, IsLeast (treeChildHybridizationNumbers n P) m ∧
      IsLeast (cherryPickingWeights n P) (m : ℤ)

/-- **The hybridisation number is the least weight of a leaf-added cherry-picking sequence.** Let
$X = \{0, \dots, n - 1\}$ with $n \ge 2$ and $\mathcal P$ a nonempty finite set of rooted
phylogenetic $X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex
other than a leaf has at least two children), each given by its family of clusters, the sets of
leaves below its vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of
them nested or disjoint. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel
edges whose root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree
$1$ and are labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree
$2$ or in-degree at least $2$ and out-degree $1$. It displays a tree $T$ with leaf set $X$ when some
binary refinement of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of $T$ is a
cluster) embeds in it, the edges of the refinement going to directed paths without common edges and
its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$. A cherry-picking sequence of $\mathcal P$ is a sequence
$(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ with entries in $X$ and $x_i \ne y_j$ for all
$1 \le i < j \le s$ such that cherry picking the pairs in this order from each tree of $\mathcal P$
leaves the family whose only cluster is $\{x_{s+1}\}$, where cherry picking $(x, y)$ replaces a tree
by the family of the nonempty sets $C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a
cherry (two distinct elements $x$ and $y$ whose singletons are clusters, every other cluster
containing both or neither), and does nothing otherwise; its weight is $s + 1 - |X|$. For a finite
set $Z$ of auxiliary leaves disjoint from $X$, a leaf-added cherry-picking sequence of $\mathcal P$
is a cherry-picking sequence, with entries in $X \cup Z$, of a set of trees obtained from
$\mathcal P$ by attaching the elements of $Z$ in turn to each tree as new leaves, where a new leaf
$z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the clusters strictly
containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or, when $|A| \ge 2$,
adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$; its weight is
$s + 1 - (|X| + |Z|)$.

Then the least value $h(\mathcal P)$ of $h(N)$ over the phylogenetic networks $N$ on $X$ that
display every tree of $\mathcal P$ and the least weight $s_+(\mathcal P)$ of a leaf-added
cherry-picking sequence of $\mathcal P$ both exist, and

$$h(\mathcal P) = s_+(\mathcal P).$$

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Theorem 2.2)][linz2019attaching]
(not read; unverified). -/
public theorem_wanted hybridizationNumber_eq_leafAddedCherryPickingNumber (n : ℕ) (hn : 2 ≤ n)
    (P : Finset (Finset (Finset ℕ))) (hP : P.Nonempty)
    (hT : ∀ T ∈ P, IsHierarchy (Finset.range n) T) :
    ∃ m : ℕ, IsLeast (hybridizationNumbers n P) m ∧
      IsLeast (leafAddedCherryPickingWeights n P) (m : ℤ)

/-- **Few auxiliary leaves turn the hybridisation number into a tree-child one.** Let
$X = \{0, \dots, n - 1\}$ with $n \ge 1$ and $\mathcal P$ a finite set of rooted phylogenetic
$X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a
leaf has at least two children), each given by its family of clusters, the sets of leaves below its
vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or
disjoint. A phylogenetic network on a set $Y$ is a rooted acyclic digraph without parallel edges
whose root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and
are labelled bijectively by $Y$, and whose other vertices have in-degree $1$ and out-degree $2$ or
in-degree at least $2$ and out-degree $1$; for $|Y| = 1$ it is the single leaf. It is tree-child
when every vertex with a child has a child of in-degree $1$. It displays a tree $T$ with leaf set
$Y$ when some binary refinement of $T$ (a rooted binary tree with leaf set $Y$ of which every
cluster of $T$ is a cluster) embeds in it, the edges of the refinement going to directed paths
without common edges and its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$. For a finite set $\mathcal Q$ of rooted phylogenetic trees with leaf set $Y$, let
$h(\mathcal Q)$ and $h_{\mathrm{tc}}(\mathcal Q)$ be the least values of $h(N)$ over the
phylogenetic networks and over the tree-child networks $N$ on $Y$ that display every tree of
$\mathcal Q$.

Then $h(\mathcal P)$ and $h_{\mathrm{tc}}(\mathcal P)$ exist, and there are an
$m \le h_{\mathrm{tc}}(\mathcal P)$ and a set $\mathcal P_Z$ of trees obtained from $\mathcal P$ by
attaching the elements of the set $Z = \{n, \dots, n + m - 1\}$ of auxiliary leaves in turn to each
tree, where a new leaf $z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the
clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or,
when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$,
such that the least value $h_{\mathrm{tc}}(\mathcal P_Z)$ over the tree-child networks on $X \cup Z$
exists and

$$h(\mathcal P) = h_{\mathrm{tc}}(\mathcal P_Z).$$

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Theorem 4.2)][linz2019attaching]
(not read; unverified), which states it for a set $Z$ of $|Z| \le h_{\mathrm{tc}}(\mathcal P)$
auxiliary leaves. -/
public theorem_wanted exists_attachLeaves_hybridizationNumber_eq_treeChildHybridizationNumber
    (n : ℕ) (hn : 0 < n) (P : Finset (Finset (Finset ℕ)))
    (hT : ∀ T ∈ P, IsHierarchy (Finset.range n) T) :
    ∃ (htc h m : ℕ) (PZ : Finset (Finset (Finset ℕ))),
      IsLeast (treeChildHybridizationNumbers n P) htc ∧ IsLeast (hybridizationNumbers n P) h ∧
      m ≤ htc ∧ AttachesLeavesToAll P PZ (Finset.Ico n (n + m)) ∧
      IsLeast (treeChildHybridizationNumbers (n + m) PZ) h

/-- **Attaching leaves can lower the least weight of a cherry-picking sequence.** Given
$X = \{0, \dots, n - 1\}$ with $n \ge 2$ and a nonempty finite set $\mathcal P$ of rooted
phylogenetic $X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex
other than a leaf has at least two children), each given by its family of clusters, the sets of
leaves below its vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of
them nested or disjoint, let $s(\mathcal P)$ be the least weight of a cherry-picking sequence of
$\mathcal P$ and $s_+(\mathcal P)$ the least weight of a leaf-added cherry-picking sequence of
$\mathcal P$. A cherry-picking sequence of $\mathcal P$ is a sequence
$(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ with entries in $X$ and $x_i \ne y_j$ for all
$1 \le i < j \le s$ such that cherry picking the pairs in this order from each tree of $\mathcal P$
leaves the family whose only cluster is $\{x_{s+1}\}$, where cherry picking $(x, y)$ replaces a tree
by the family of the nonempty sets $C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a
cherry (two distinct elements $x$ and $y$ whose singletons are clusters, every other cluster
containing both or neither), and does nothing otherwise; its weight is $s + 1 - |X|$. For a finite
set $Z$ of auxiliary leaves disjoint from $X$, a leaf-added cherry-picking sequence of $\mathcal P$
is a cherry-picking sequence, with entries in $X \cup Z$, of a set of trees obtained from
$\mathcal P$ by attaching the elements of $Z$ in turn to each tree as new leaves, where a new leaf
$z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the clusters strictly
containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or, when $|A| \ge 2$,
adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$; its weight is
$s + 1 - (|X| + |Z|)$.

Whenever both least values exist, $s_+(\mathcal P) \le s(\mathcal P)$; and for some such $n$ and
$\mathcal P$ both exist and $s_+(\mathcal P) < s(\mathcal P)$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2, p. 11, and Figure 2)][linz2019attaching]
(not read; unverified). -/
public theorem_wanted leafAddedCherryPickingNumber_le_and_exists_lt :
    (∀ (n : ℕ) (P : Finset (Finset (Finset ℕ))) (a b : ℤ), 2 ≤ n → P.Nonempty →
      (∀ T ∈ P, IsHierarchy (Finset.range n) T) →
      IsLeast (leafAddedCherryPickingWeights n P) a → IsLeast (cherryPickingWeights n P) b →
      a ≤ b) ∧
    ∃ (n : ℕ) (P : Finset (Finset (Finset ℕ))) (a b : ℤ), 2 ≤ n ∧ P.Nonempty ∧
      (∀ T ∈ P, IsHierarchy (Finset.range n) T) ∧
      IsLeast (leafAddedCherryPickingWeights n P) a ∧ IsLeast (cherryPickingWeights n P) b ∧
      a < b

/-! ### Tree-child networks displaying all trees -/

/-- **Some tree-child network displays all binary phylogenetic trees.** For every $n \ge 2$ there is
a tree-child network on $X = \{0, \dots, n - 1\}$ that displays every rooted binary phylogenetic
$X$-tree. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose
root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are
labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or
in-degree at least $2$ and out-degree $1$. It is tree-child when every vertex with a child has a
child of in-degree $1$. It displays a rooted binary tree with leaf set $X$, given by a planar
drawing, when the tree embeds in it, its edges going to directed paths without common edges and its
leaves to the leaves with the same labels.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Theorem 1.3)][linz2019attaching]
(not read; unverified), which proves it for the universal network $U_n$ constructed there. -/
public theorem_wanted exists_treeChild_displays_all_binary (n : ℕ) (hn : 2 ≤ n) :
    ∃ N : Network, IsNetwork n N ∧ TreeChild N ∧
      ∀ T : PlaneTree.On (Finset.range n), Displays N T.val

/-- **Every set of phylogenetic trees is displayed by a tree-child network.** Let
$X = \{0, \dots, n - 1\}$ with $n \ge 1$ and $\mathcal P$ a finite set of rooted phylogenetic
$X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a
leaf has at least two children), each given by its family of clusters, the sets of leaves below its
vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or
disjoint. Some tree-child network on $X$ displays every tree of $\mathcal P$. A phylogenetic network
on $X$ is a rooted acyclic digraph without parallel edges whose root has out-degree $2$, whose
leaves (the vertices of out-degree $0$) have in-degree $1$ and are labelled bijectively by $X$, and
whose other vertices have in-degree $1$ and out-degree $2$ or in-degree at least $2$ and out-degree
$1$; for $n = 1$ it is the single leaf. It is tree-child when every vertex with a child has a child
of in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary refinement of $T$ (a
rooted binary tree with leaf set $X$ of which every cluster of $T$ is a cluster) embeds in it, the
edges of the refinement going to directed paths without common edges and its leaves to the leaves
with the same labels.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Corollary 1.4)][linz2019attaching]
(not read; unverified). -/
public theorem_wanted exists_treeChild_displaysTree (n : ℕ) (hn : 0 < n)
    (P : Finset (Finset (Finset ℕ))) (hT : ∀ T ∈ P, IsHierarchy (Finset.range n) T) :
    ∃ N : Network, IsNetwork n N ∧ TreeChild N ∧ ∀ T ∈ P, DisplaysTree N (Finset.range n) T

/-! ### MINIMUM TREE-CHILD HYBRIDISATION is NP-complete -/

/-- **MINIMUM TREE-CHILD HYBRIDISATION belongs to NP.** The problem of deciding, for a finite set of
rooted phylogenetic trees with leaf set $X = \{0, \dots, n - 1\}$, $n \ge 1$, given by lists of
their clusters (the sets of leaves below their vertices), and a bound $k \ge 1$, whether some
tree-child network on these leaves displays every tree and has hybridisation number at most $k$ is
in NP for the canonical binary encoding of the instances: a yes-instance has a polynomially bounded
certificate that a polynomial-time procedure verifies. A phylogenetic network on $X$ is a rooted
acyclic digraph without parallel edges whose root has out-degree $2$, whose leaves (the vertices of
out-degree $0$) have in-degree $1$ and are labelled bijectively by $X$, and whose other vertices
have in-degree $1$ and out-degree $2$ or in-degree at least $2$ and out-degree $1$; for $n = 1$ it
is the single leaf. It is tree-child when every vertex with a child has a child of in-degree $1$. It
displays a tree $T$ with leaf set $X$ when some binary refinement of $T$ (a rooted binary tree with
leaf set $X$ of which every cluster of $T$ is a cluster) embeds in it, the edges of the refinement
going to directed paths without common edges and its leaves to the leaves with the same labels. Its
hybridisation number is $h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and
$d^-(v)$ the in-degree of a vertex $v$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Theorem 1.2)][linz2019attaching]
(not read; unverified), which states that the problem is NP-complete. -/
public theorem_wanted minimumTreeChildHybridization_mem_NP :
    minimumTreeChildHybridizationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM TREE-CHILD HYBRIDISATION.** SAT, the problem of deciding whether a bit
string encodes a satisfiable formula in conjunctive normal form, has a polynomial-time many-one
reduction to the problem of deciding, for a finite set of rooted phylogenetic trees with leaf set
$X = \{0, \dots, n - 1\}$, $n \ge 1$, given by lists of their clusters (the sets of leaves below
their vertices), and a bound $k \ge 1$, whether some tree-child network on these leaves displays
every tree and has hybridisation number at most $k$, for the canonical binary encoding of its
instances; the reduction preserves the answer on every bit string. A phylogenetic network on $X$ is
a rooted acyclic digraph without parallel edges whose root has out-degree $2$, whose leaves (the
vertices of out-degree $0$) have in-degree $1$ and are labelled bijectively by $X$, and whose other
vertices have in-degree $1$ and out-degree $2$ or in-degree at least $2$ and out-degree $1$; for
$n = 1$ it is the single leaf. It is tree-child when every vertex with a child has a child of
in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary refinement of $T$ (a rooted
binary tree with leaf set $X$ of which every cluster of $T$ is a cluster) embeds in it, the edges of
the refinement going to directed paths without common edges and its leaves to the leaves with the
same labels. Its hybridisation number is $h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is
its root and $d^-(v)$ the in-degree of a vertex $v$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (Theorem 1.2)][linz2019attaching]
(not read; unverified), which states that the problem is NP-complete. -/
public theorem_wanted satDec_polyManyOneRed_minimumTreeChildHybridization :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumTreeChildHybridizationDec

end WantedExt.Biology.Phylogenetics.LeafAddedCherryPickingWanted
