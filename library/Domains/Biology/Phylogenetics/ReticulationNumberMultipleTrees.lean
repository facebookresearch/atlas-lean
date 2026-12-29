/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TransmissionTreeCount
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
public import Mathlib.Data.Finset.Option
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Partition.Finpartition

/-!
# Reticulation number of a set of rooted binary phylogenetic trees

A phylogenetic network on a set $X$ of taxa is a rooted acyclic directed graph whose leaves are
labelled bijectively by $X$, whose tree nodes have one parent and two children and whose
reticulations have at least two parents and one child. It displays a rooted binary phylogenetic
tree $T$ on $X$ when $T$ is obtained by keeping one incoming arc at each reticulation, deleting the
leaves without taxa and suppressing the vertices with one parent and one child, and a root left
with one child. The reticulation number $R(\mathcal T)$ of a set $\mathcal T$ of trees on $X$ is
the least sum, over the reticulations $v$ of a network displaying every tree of $\mathcal T$, of
the number of parents of $v$ minus one.

## Main definitions

* `Network`, `Network.IsNetwork`: phylogenetic networks on taxa `X`, with vertices `Fin size`.
* `Network.reticulations`: the reticulation number $R(N)$ of a network.
* `Network.IsSwitching`, `Network.below`, `treeClusters`, `Network.Displays`: switchings, the taxa
  below a vertex for a switching, the clusters of a tree, and the display of a rooted binary
  phylogenetic tree by a network.
* `reticulationNumber`: the reticulation number $R(\mathcal T)$ of a set of trees.
* `IsCaterpillar`, `caterpillar`: caterpillar trees, through
  `TransmissionTrees.IsCaterpillar` of the shape of a drawing, and the caterpillar of a numbering
  of the taxa; the caterpillars of a numbering and of the reversed numbering are conjugate.
* `restrictClusters`, `AgreeOn`: the clusters of the restriction of a tree to a subset of the taxa,
  and two trees with a common rooted agreement subtree on a subset.
* `withOutgroup`, `span`, `IsAgreementForest`, `IsAcyclicAgreementForest`, `maafSize`: agreement
  forests of two trees with an outgroup, acyclic ones, and the size of a maximum acyclic agreement
  forest.

## Main results

* `reticulationNumber_le`, `exists_reticulations_eq_reticulationNumber`,
  `reticulationNumber_mono`: a displaying network bounds $R(\mathcal T)$, the minimum is attained
  as soon as some network displays every tree, and $R$ does not decrease when trees are added to a
  set, provided some network displays the enlarged set.

The upper bounds of Wu and Zhang on $R(\mathcal T)$ for three or more trees, and the facts on two
trees they use, are stated in
`WantedExt.Biology.Phylogenetics.ReticulationNumberMultipleTreesWanted`.

## Conventions

A tree is given by its planar drawings (`PlaneTree.On X`); a definition about a tree asks for some
drawing of it. The clusters of a drawing are the sets of taxa below its vertices, and the clusters
of a restriction are the nonempty intersections of the clusters with the subset. The vertices of a
network are `0, …, size - 1`, and `leaf x` is the leaf of the taxon `x ∈ X` (values outside `X` are
not used). A tree is displayed when the nonempty sets of taxa below the vertices, for some choice of
one parent at each reticulation, are its clusters; a root left with one child is removed as well.

`FewReticulationNetworkCounts.IsNetwork` asks a root of out-degree exactly two, reticulations of
in-degree exactly two and no leaf labels, so the networks here, with the source's degrees (Section
2) and leaf labels, are a separate structure; they reuse its in-degree and the out-degree of
`Digraph.SecondNeighborhood`. Agreement forests have the same form as
`RootedSPRAgreementForestDefs.IsRootedAgreementForest`, which, like `TBRDistanceDefs`, is stated
for unrooted trees (with a root leaf) and has no acyclicity condition, while
`AcyclicAgreementForestApprox` works with trees with named forks and an operational display by
cutting; the library has no map from `RootedBinaryTree X` to those trees, so the forests here are
stated on drawings.

## References

* Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple trees in
  a phylogenetic network*, arXiv:2408.14202v1 (2024), Sections 1–2.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)
open Digraph.SecondNeighborhood (outDegree)

variable {α : Type*}

/-! ### Phylogenetic networks -/

/-- **A network on a set of taxa.** For a finite set $X$ of taxa, the data of a network on $X$: a
number $k$ of vertices, numbered $0, \dots, k - 1$, a directed graph on them without parallel arcs,
a root, and for each taxon $x \in X$ the vertex of its leaf. Whether these data form a phylogenetic
network is `Network.IsNetwork`.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2 (phylogenetic networks:
rooted acyclic directed graphs with labelled leaves). -/
structure Network (X : Finset α) where
  /-- The number of vertices. -/
  size : ℕ
  /-- The arcs. -/
  graph : Digraph (Fin size)
  /-- The root. -/
  root : Fin size
  /-- The leaf of each taxon of `X`. -/
  leaf : α → Fin size

namespace Network

variable {X : Finset α} (N : Network X)

/-- **Phylogenetic network.** For a finite set $X$ of taxa, a network on $X$ is a phylogenetic
network when its directed graph has no directed cycle; the root has in-degree $0$ and out-degree at
least $2$; every other vertex is a leaf (in-degree $1$ and out-degree $0$), a tree node (in-degree
$1$ and out-degree $2$) or a reticulation (in-degree at least $2$ and out-degree $1$); and the
leaves are labelled bijectively by $X$: distinct taxa have distinct leaves, and the leaves are
exactly the vertices of the taxa.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2 (leaves, tree nodes,
reticulation nodes and the root), where a leaf is any vertex of out-degree $0$; the in-degree $1$ of
a leaf is that of the ATLAS roadmap page *Upper bounds on the reticulation number of three or more
trees*. -/
def IsNetwork : Prop :=
  N.graph.IsAcyclic ∧ Set.InjOn N.leaf X ∧
    (∀ v, (∃ x ∈ X, N.leaf x = v) ↔
      v ≠ N.root ∧ inDegree N.graph v = 1 ∧ outDegree N.graph v = 0) ∧
    inDegree N.graph N.root = 0 ∧ 2 ≤ outDegree N.graph N.root ∧
    ∀ v, v ≠ N.root →
      (inDegree N.graph v = 1 ∧ outDegree N.graph v = 0) ∨
        (inDegree N.graph v = 1 ∧ outDegree N.graph v = 2) ∨
        (2 ≤ inDegree N.graph v ∧ outDegree N.graph v = 1)

/-- **Reticulation number of a network.** For a network $N$, the number
$R(N) = \sum_v (i(v) - 1)$, the sum over its vertices $v$ of the in-degree $i(v)$ minus one, each
term truncated at $0$, so that only the vertices with at least two parents count: the
reticulations, in a phylogenetic network.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2, Eq. (1), which sums
$i(v) - 1$ over all the vertices, the root included; the sum over the reticulations, which the
truncation at $0$ encodes, is that of the ATLAS roadmap page *Upper bounds on the reticulation
number of three or more trees*. -/
noncomputable def reticulations : ℕ :=
  ∑ v, (inDegree N.graph v - 1)

/-- **Switching of a network.** For a network $N$, a map $p$ from its vertices to its vertices is a
switching when $p(v)$ is a parent of $v$ for every vertex $v$ other than the root: it keeps the
incoming arc $p(v) \to v$ at each such vertex, the only one of a tree node or a leaf and a chosen
one of a reticulation. The value of $p$ at the root is not used.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 1 (the display of a tree
first keeps a single incoming arc at every vertex). -/
def IsSwitching (p : Fin N.size → Fin N.size) : Prop :=
  ∀ v, v ≠ N.root → N.graph.Adj (p v) v

/-- **Taxa below a vertex for a switching.** For a network $N$ on taxa $X$, a map $p$ from its
vertices to its vertices and a vertex $v$, the set $X_p(v)$ of the taxa $x \in X$ whose leaf
reaches $v$ by following $p$ upwards at most $k$ times, $k$ the number of vertices, a step from the
root staying at the root: the taxa below $v$ for the kept arcs $p(w) \to w$ of a switching $p$.

Source: derived here. -/
def below [DecidableEq α] (p : Fin N.size → Fin N.size) (v : Fin N.size) : Finset α :=
  X.filter fun x => v ∈ (Finset.range (N.size + 1)).image fun i =>
    (fun w => if w = N.root then N.root else p w)^[i] (N.leaf x)

end Network

/-- **Clusters of a drawing.** For a planar drawing $t$ of a rooted binary tree with labelled
leaves, the finite set of its clusters: the sets of labels of the leaves below the vertices of
$t$, the root and the leaves included.

Source: derived here. -/
def treeClusters [DecidableEq α] (t : PlaneTree α) : Finset (Finset α) :=
  t.nodes.biUnion fun q => ((t.subtreeAt q).map fun s => s.leaves.toFinset).toFinset

namespace Network

variable {X : Finset α} (N : Network X)

/-- **Display of a tree by a network.** Let $N$ be a network on a finite set $X$ of taxa and $T$ a
rooted binary phylogenetic tree on $X$. $N$ displays $T$ when, for some switching $p$ of $N$, which
keeps the incoming arc $p(v) \to v$ at each vertex $v$ other than the root (the only one of a tree
node or a leaf, a chosen one of a reticulation), the nonempty sets $X_p(v)$, over the vertices $v$
of $N$, are exactly the clusters of $T$, the sets of taxa below the vertices of $T$. Here $X_p(v)$
is the set of taxa whose leaf lies below $v$ in the tree of kept arcs. The vertices with no taxon
below them are thus dropped, and a root left with one child counts as suppressed.

Source: introduced here, for the display of a tree by a network of Y. Wu and L. Zhang, *Bounding
the number of reticulation events for displaying multiple trees in a phylogenetic network*,
arXiv:2408.14202v1 (2024), Section 1, which is defined there as obtaining $T$ from the network by
keeping a single incoming arc at every vertex, then repeatedly removing the leaves without labels,
and finally suppressing the vertices with one parent and one child. -/
def Displays [DecidableEq α] (T : RootedBinaryTree X) : Prop :=
  ∃ t : PlaneTree.On X, ⟦t⟧ = T ∧ ∃ p, N.IsSwitching p ∧
    (Finset.univ.image (N.below p)).filter (·.Nonempty) = treeClusters t.1

end Network

/-- **Reticulation number of a set of trees.** For a finite set $X$ of taxa and a set $\mathcal T$
of rooted binary phylogenetic trees on $X$, the number $R(\mathcal T)$: the least reticulation
number $R(N)$ of a phylogenetic network $N$ on $X$ that displays every tree of $\mathcal T$, and
$0$ when no phylogenetic network on $X$ displays every tree of $\mathcal T$.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 1 (the reticulation number
$R(\mathcal T)$ for displaying $\mathcal T$, the least $R(N)$ of a network displaying each tree of
$\mathcal T$). -/
noncomputable def reticulationNumber [DecidableEq α] (X : Finset α)
    (𝒯 : Set (RootedBinaryTree X)) : ℕ :=
  sInf {k | ∃ N : Network X, N.IsNetwork ∧ (∀ T ∈ 𝒯, N.Displays T) ∧ N.reticulations = k}

/-! ### Caterpillars and agreement -/

/-- **Caterpillar tree.** A rooted binary phylogenetic tree on a finite set $X$ of taxa is a
caterpillar when every internal vertex has at least one leaf among its children: some drawing of
it has an unlabelled shape that is a caterpillar, each internal node having a tip among its two
children.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2 (caterpillar trees). -/
def IsCaterpillar {X : Finset α} (T : RootedBinaryTree X) : Prop :=
  ∃ t : PlaneTree.On X, ⟦t⟧ = T ∧
    Domains.Biology.Epidemiology.TransmissionTrees.IsCaterpillar t.1.shape

/-- **Caterpillar of a numbering.** For a natural number $n$ and taxa
$\ell_0, \ell_1, \dots, \ell_{n+1}$, the caterpillar
$C(\ell_0 \ell_1 \cdots \ell_{n-1} \{\ell_n \ell_{n+1}\})$: its root has the leaf $\ell_0$ as a
child, the other child has the leaf $\ell_1$, and so on, and the deepest internal vertex has the two
leaves $\ell_n$ and $\ell_{n+1}$. The caterpillars of $\ell_0, \dots, \ell_{n+1}$ and of the
reversed numbering $\ell_{n+1}, \dots, \ell_0$ are conjugate.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2 (the caterpillar
$C(\ell_1 \ell_2 \cdots \ell_{n-2} \{\ell_{n-1} \ell_n\})$ of a permutation and conjugate
caterpillars). -/
def caterpillar : (n : ℕ) → (Fin (n + 2) → α) → PlaneTree α
  | 0, ℓ => .node (.leaf (ℓ 0)) (.leaf (ℓ 1))
  | n + 1, ℓ => .node (.leaf (ℓ 0)) (caterpillar n (ℓ ∘ Fin.succ))

/-- **Clusters of a restriction.** For a planar drawing $t$ of a rooted binary tree and a finite
set $Y$ of labels, the clusters of the restriction $t|_Y$, the subtree spanned by the leaves with
labels in $Y$ with its vertices of one child suppressed: the nonempty sets $C \cap Y$ for the
clusters $C$ of $t$.

Source: derived here. -/
def restrictClusters [DecidableEq α] (t : PlaneTree α) (Y : Finset α) : Finset (Finset α) :=
  ((treeClusters t).image (· ∩ Y)).filter (·.Nonempty)

/-- **Rooted agreement subtree.** Two rooted binary phylogenetic trees $T$ and $T'$ on a finite set
$X$ of taxa have a rooted agreement subtree with taxon set $Y \subseteq X$ when the restrictions
$T|_Y$ and $T'|_Y$, the subtrees spanned by $Y$ with their vertices of one child suppressed, have
the same clusters, the nonempty sets $C \cap Y$ for the clusters $C$ of $T$ (respectively $T'$). Its
size is the number of taxa in $Y$.

Source: introduced here, for the rooted agreement subtrees of Y. Wu and L. Zhang, *Bounding the
number of reticulation events for displaying multiple trees in a phylogenetic network*,
arXiv:2408.14202v1 (2024), Section 2.2 and Proposition 3.1, where an agreement subtree is a subtree,
spanned by some of the taxa, that every one of the trees contains, its size being its number of
taxa. -/
def AgreeOn [DecidableEq α] {X : Finset α} (T T' : RootedBinaryTree X) (Y : Finset α) : Prop :=
  Y ⊆ X ∧ ∃ t t' : PlaneTree.On X, ⟦t⟧ = T ∧ ⟦t'⟧ = T' ∧
    restrictClusters t.1 Y = restrictClusters t'.1 Y

/-! ### Agreement forests -/

/-- **Adding an outgroup.** For a planar drawing $t$ of a rooted binary tree with labels in a type
$\alpha$, the drawing with labels in $\alpha$ together with one new label, the outgroup $\rho$: a
new root whose two children are the root of $t$ and a leaf labelled $\rho$.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2.1 (each tree is assumed to
have an outgroup taxon, which roots it when agreement forests are compared). -/
def withOutgroup (t : PlaneTree α) : PlaneTree (Option α) :=
  .node (t.relabel some) (.leaf none)

/-- **Vertices of the subtree spanned by a set.** For a planar drawing $t$ of a rooted binary tree
and a finite set $B$ of labels, the addresses of the vertices below which some leaf has a label in
$B$ and neither of whose children has all of $B$ below it. When every label in $B$ is the label of
a leaf of $t$, these are the vertices of the minimal subtree $t(B)$ that joins the leaves with
labels in $B$.

Source: derived here. -/
def span [DecidableEq α] (t : PlaneTree α) (B : Finset α) : Set (List Bool) :=
  {q | ∃ s, t.subtreeAt q = some s ∧ (s.leaves.toFinset ∩ B).Nonempty ∧
    ∀ l r, s = .node l r → ¬ B ⊆ l.leaves.toFinset ∧ ¬ B ⊆ r.leaves.toFinset}

/-- **Agreement forest.** Let $u$ and $u'$ be planar drawings of two rooted binary trees and $F$ a
partition of a finite set $Y$ of labels, in the use here the set of labels of both drawings. $F$ is
an agreement forest of $u$ and $u'$ when each part $B$ of $F$ gives the same restriction, $u|_B$
and $u'|_B$ having the same clusters, the nonempty sets $C \cap B$ for the clusters $C$; and the
subtrees $u(B)$ spanned by different parts share no vertex, and likewise the subtrees $u'(B)$. The
trees $u|_B$ are its components.

Source: introduced here, for the agreement forests of Y. Wu and L. Zhang, *Bounding the number of
reticulation events for displaying multiple trees in a phylogenetic network*, arXiv:2408.14202v1
(2024), Section 2.1, where the components are trees whose taxon sets partition the taxa, and the
forest arises from each of the trees by removing some edges, repeatedly removing the leaves without
labels and suppressing the vertices of degree two. -/
def IsAgreementForest [DecidableEq α] {Y : Finset α} (u u' : PlaneTree α) (F : Finpartition Y) :
    Prop :=
  (∀ B ∈ F.parts, restrictClusters u B = restrictClusters u' B) ∧
    ∀ B ∈ F.parts, ∀ B' ∈ F.parts, B ≠ B' →
      Disjoint (span u B) (span u B') ∧ Disjoint (span u' B) (span u' B')

/-- **Acyclic agreement forest.** An agreement forest $F$ of two planar drawings $u$ and $u'$ is
acyclic when the graph on its parts has no directed cycle, where there is an arc from a part $B$ to
a different part $B'$ when, in $u$ or in $u'$, the root of the subtree spanned by $B$ lies on the
path from the root of the drawing to the root of the subtree spanned by $B'$. The root of the
subtree spanned by $B$ is its vertex with all of $B$ below it.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2.1 (the graph $G(F)$ of an
agreement forest and acyclic agreement forests). -/
def IsAcyclicAgreementForest [DecidableEq α] {Y : Finset α} (u u' : PlaneTree α)
    (F : Finpartition Y) : Prop :=
  IsAgreementForest u u' F ∧
    let IsSpanRoot := fun (w : PlaneTree α) (B : Finset α) (q : List Bool) =>
      q ∈ span w B ∧ ∃ s, w.subtreeAt q = some s ∧ B ⊆ s.leaves.toFinset
    let Above := fun (w : PlaneTree α) (B B' : Finset α) =>
      ∃ q q', IsSpanRoot w B q ∧ IsSpanRoot w B' q' ∧ q <+: q'
    ∀ B ∈ F.parts, ¬ Relation.TransGen
      (fun B B' => B ∈ F.parts ∧ B' ∈ F.parts ∧ B ≠ B' ∧ (Above u B B' ∨ Above u' B B')) B B

/-- **Size of a maximum acyclic agreement forest.** For two rooted binary phylogenetic trees $T$
and $T'$ on a finite set $X$ of taxa, the least number of components of an acyclic agreement forest
of $T$ and $T'$ with an outgroup $\rho$ added to both, a partition of $X \cup \{\rho\}$.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 2.1 (the maximum acyclic
agreement forest has the smallest number of components among the acyclic agreement forests; each
tree has an added outgroup). -/
noncomputable def maafSize [DecidableEq α] {X : Finset α} (T T' : RootedBinaryTree X) : ℕ :=
  sInf {k | ∃ t t' : PlaneTree.On X, ⟦t⟧ = T ∧ ⟦t'⟧ = T' ∧
    ∃ F : Finpartition (Finset.insertNone X),
      IsAcyclicAgreementForest (withOutgroup t.1) (withOutgroup t'.1) F ∧ F.parts.card = k}

/-! ### The minimum -/

section Minimum

variable [DecidableEq α] {X : Finset α}

/-- **A displaying network bounds the reticulation number.** For a finite set $X$ of taxa, a set
$\mathcal T$ of rooted binary phylogenetic trees on $X$ and a phylogenetic network $N$ on $X$ that
displays every tree of $\mathcal T$, $R(\mathcal T) \le R(N)$.

Source: derived here. -/
theorem reticulationNumber_le {𝒯 : Set (RootedBinaryTree X)} {N : Network X}
    (hN : N.IsNetwork) (hD : ∀ T ∈ 𝒯, N.Displays T) :
    reticulationNumber X 𝒯 ≤ N.reticulations :=
  Nat.sInf_le ⟨N, hN, hD, rfl⟩

/-- **The reticulation number is attained.** For a finite set $X$ of taxa and a set $\mathcal T$ of
rooted binary phylogenetic trees on $X$ such that some phylogenetic network on $X$ displays every
tree of $\mathcal T$, some phylogenetic network on $X$ displays every tree of $\mathcal T$ and has
reticulation number exactly $R(\mathcal T)$.

Source: derived here. -/
theorem exists_reticulations_eq_reticulationNumber {𝒯 : Set (RootedBinaryTree X)}
    (h : ∃ N : Network X, N.IsNetwork ∧ ∀ T ∈ 𝒯, N.Displays T) :
    ∃ N : Network X, N.IsNetwork ∧ (∀ T ∈ 𝒯, N.Displays T) ∧
      N.reticulations = reticulationNumber X 𝒯 := by
  obtain ⟨N, hN, hD⟩ := h
  exact Nat.sInf_mem
    (s := {k | ∃ N : Network X, N.IsNetwork ∧ (∀ T ∈ 𝒯, N.Displays T) ∧ N.reticulations = k})
    ⟨N.reticulations, N, hN, hD, rfl⟩

/-- **Adding trees does not lower the reticulation number.** For a finite set $X$ of taxa and sets
$\mathcal T \subseteq \mathcal T'$ of rooted binary phylogenetic trees on $X$ such that some
phylogenetic network on $X$ displays every tree of $\mathcal T'$,
$R(\mathcal T) \le R(\mathcal T')$.

Source: derived here. -/
theorem reticulationNumber_mono {𝒯 𝒯' : Set (RootedBinaryTree X)} (h𝒯 : 𝒯 ⊆ 𝒯')
    (h : ∃ N : Network X, N.IsNetwork ∧ ∀ T ∈ 𝒯', N.Displays T) :
    reticulationNumber X 𝒯 ≤ reticulationNumber X 𝒯' := by
  obtain ⟨N, hN, hD, hk⟩ := exists_reticulations_eq_reticulationNumber h
  rw [← hk]
  exact reticulationNumber_le hN fun T hT => hD T (h𝒯 hT)

end Minimum

end Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees
