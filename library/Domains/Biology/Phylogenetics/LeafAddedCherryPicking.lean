/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.TreeChildHybridizationDefs
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Cherry picking, leaf attachment and hybridisation numbers of sets of phylogenetic trees

Linz and Semple characterise the minimum hybridisation number of a finite set $\mathcal P$ of rooted
phylogenetic $X$-trees, which need not be binary, by sequences of ordered pairs of leaves that pick
cherries from all trees of $\mathcal P$ at once, after auxiliary leaves are attached to the trees
(not read; unverified). This module defines cherries, cherry picking, cherry-picking sequences, the
attachment of new leaves, leaf-added cherry-picking sequences and binary refinements of trees; the
display of a tree by a phylogenetic network; the sets of values whose least elements are the
hybridisation numbers and the least weights that the characterisations compare; and the decision
problem MINIMUM TREE-CHILD HYBRIDISATION. The characterisations themselves are stated in
`WantedExt.Biology.Phylogenetics.LeafAddedCherryPickingWanted`.

## Main definitions

* `IsCherry`, `pickCherry`: cherries of a tree and cherry picking an ordered pair of leaves;
* `IsCherryPickingSequence`: a sequence $(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ that
  reduces every tree of a set to the single vertex $x_{s+1}$;
* `AttachesLeaf`, `AttachesLeaves`, `AttachesLeavesToAll`: attaching one new leaf, a set of new
  leaves, and a set of new leaves to every tree of a set;
* `IsLeafAddedCherryPickingSequence`: a cherry-picking sequence for the trees that attaching
  auxiliary leaves produces;
* `IsBinaryRefinement`: binary refinements of a rooted phylogenetic tree;
* `DisplaysTree`: the display of a rooted phylogenetic tree by a phylogenetic network;
* `treeChildHybridizationNumbers`, `hybridizationNumbers`, `cherryPickingWeights`,
  `leafAddedCherryPickingWeights`: the sets of values whose least elements are
  $h_{\mathrm{tc}}(\mathcal P)$, $h(\mathcal P)$, $s(\mathcal P)$ and $s_+(\mathcal P)$;
* `MinimumTreeChildHybridizationInstance`, `WellFormed`, `MinimumTreeChildHybridizationFeasible`,
  `minimumTreeChildHybridizationDec`: MINIMUM TREE-CHILD HYBRIDISATION as a decision problem on
  bit strings.

## Implementation notes

Leaves are natural numbers. A rooted phylogenetic tree is given by its family of clusters, the sets
of leaves below its vertices (a hierarchy on its leaf set,
`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`), and its leaves are the elements whose
singletons are clusters. The definitions on trees are written on clusters: the source's operations
on trees (deleting a leaf and suppressing its parent, attaching a leaf in one of three ways,
refining a tree) appear in the `Source:` paragraphs of their docstrings, and the definitions here
are the corresponding changes of the clusters. Binary trees are planar drawings,
`MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree`; their clusters are read off the subtrees at
their nodes (`PlaneTree.nodes`, `PlaneTree.subtreeAt`).

Networks are the network codes `WantedExt.Biology.TreeChildHybridizationWanted.Network` of
`Domains.Biology.Phylogenetics.TreeChildHybridizationDefs`, with `IsNetwork n`. For $n \ge 2$ its
conditions are those of the networks of Linz and Semple's Section 1 (not read; unverified) on
$X = \{0, \dots, n - 1\}$: the root has out-degree $2$, the vertices of out-degree $0$ are the
leaves, of in-degree $1$ and labelled bijectively by $X$, and every other vertex has in-degree $1$
and out-degree $2$ or in-degree at least $2$ and out-degree $1$. For $n = 1$ it admits only the
single vertex, which their Section 1 allows when $|X| = 1$ in addition to the networks satisfying
these conditions (not read; unverified). On networks satisfying `IsNetwork n`, `TreeChild` and
`hybridization` are the tree-child property and the hybridisation number $h(N)$ of their Section 1
(not read; unverified). A binary tree is displayed (`Displays`) when it embeds, its edges sent to
directed paths without common edges; their Section 1 defines display by deleting edges and leaves
and suppressing vertices, and applies it to a binary refinement of the tree (not read; unverified).
A network displays a tree when it displays a binary refinement of it (`DisplaysTree`).

Well-formed instances of MINIMUM TREE-CHILD HYBRIDISATION have at least one leaf and a bound
$k \ge 1$, the positive integer of the decision problem of Linz and Semple's Section 1
(not read; unverified); the decision problem rejects every instance with bound $0$.

The bodies of the definitions are not exposed. Each definition other than `AttachesLeaves` and the
instance abbreviation has a public unfolding lemma (`isCherry_iff`, `pickCherry_def`,
`isCherryPickingSequence_iff`, `attachesLeaf_iff`, `attachesLeavesToAll_iff`,
`isLeafAddedCherryPickingSequence_iff`, `isBinaryRefinement_iff`, `displaysTree_iff`, the `mem_…`
lemmas of the four value sets, `clusterSet_def`, `wellFormed_iff`,
`minimumTreeChildHybridizationFeasible_iff` and `minimumTreeChildHybridizationDec_def`).

## References

* [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
  hybridisation number for a set of phylogenies* (§1 and §2)][linz2019attaching]
  (not read; unverified)
-/

public section

namespace Domains.Biology.Phylogenetics.LeafAddedCherryPicking

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open WantedExt.Biology.TreeChildHybridizationWanted
  (Network IsNetwork TreeChild hybridization Displays Sequence weight)

/-! ### Cherries and cherry picking -/

/-- **Cherry of a rooted phylogenetic tree.** Let $T$ be a rooted phylogenetic tree, given by its
family of clusters (the sets of leaves below its vertices), and call $x$ a leaf of $T$ when $\{x\}$
is a cluster. Two leaves $x \ne y$ of $T$ form a cherry $\{x, y\}$ when every cluster of $T$ other
than $\{x\}$ and $\{y\}$ contains both $x$ and $y$ or neither of them.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified),
where a cherry is a pair of leaves with the same parent. -/
def IsCherry (T : Finset (Finset ℕ)) (x y : ℕ) : Prop :=
  x ≠ y ∧ {x} ∈ T ∧ {y} ∈ T ∧ ∀ C ∈ T, C ≠ {x} → C ≠ {y} → (x ∈ C ↔ y ∈ C)

/-- Whether two elements form a cherry of a tree is decidable, by deciding its defining
conjunction. -/
instance instDecidableIsCherry (T : Finset (Finset ℕ)) (x y : ℕ) :
    Decidable (IsCherry T x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ {x} ∈ T ∧ {y} ∈ T ∧
    ∀ C ∈ T, C ≠ {x} → C ≠ {y} → (x ∈ C ↔ y ∈ C)))

/-- Two elements $x$ and $y$ form a cherry of $T$ exactly when $x \ne y$, the singletons
$\{x\}$ and $\{y\}$ are clusters of $T$, and every other cluster of $T$ contains both or neither of
them. -/
theorem isCherry_iff {T : Finset (Finset ℕ)} {x y : ℕ} :
    IsCherry T x y ↔
      x ≠ y ∧ {x} ∈ T ∧ {y} ∈ T ∧ ∀ C ∈ T, C ≠ {x} → C ≠ {y} → (x ∈ C ↔ y ∈ C) :=
  Iff.rfl

/-- **Cherry picking.** Let $T$ be a rooted phylogenetic tree, given by its family of clusters (the
sets of leaves below its vertices), and $(x, y)$ an ordered pair. If $\{x, y\}$ is a cherry of $T$
(two distinct elements $x$ and $y$ whose singletons are clusters, every other cluster containing
both or neither), cherry picking $(x, y)$ replaces $T$ by the family of the nonempty sets
$C \setminus \{x\}$ for the clusters $C$ of $T$; otherwise it leaves $T$ unchanged.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified),
where cherry picking $(x, y)$ from a tree $T$ gives $T \setminus x$, obtained by removing the leaf
$x$ with the edge into it and then, when the former parent of $x$ is left with one child,
suppressing that parent (or, at the root, removing it with its remaining edge), when $\{x, y\}$ is a
cherry, a pair of leaves with the same parent, and leaves $T$ unchanged otherwise. -/
def pickCherry (x y : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  if IsCherry T x y then (T.image fun C => C.erase x).erase ∅ else T

/-- Cherry picking $(x, y)$ from $T$ gives the family of the nonempty sets $C \setminus \{x\}$ for
the clusters $C$ of $T$ when $\{x, y\}$ is a cherry of $T$, and $T$ itself otherwise. -/
theorem pickCherry_def (x y : ℕ) (T : Finset (Finset ℕ)) :
    pickCherry x y T = if IsCherry T x y then (T.image fun C => C.erase x).erase ∅ else T := by
  rw [pickCherry]

/-- **Cherry-picking sequence.** Let $X$ be a finite set and $\mathcal P$ a finite set of rooted
phylogenetic trees, each given by its family of clusters (the sets of leaves below its vertices). A
sequence $\sigma = (x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$, given by its pairs and its last
entry $x_{s+1}$, with all of $x_1, y_1, \dots, x_s, y_s, x_{s+1}$ in $X$, is a cherry-picking
sequence of $\mathcal P$ when $x_i \ne y_j$ for all $1 \le i < j \le s$, and cherry picking
$(x_1, y_1), \dots, (x_s, y_s)$ in this order from each tree of $\mathcal P$ leaves the family whose
only cluster is $\{x_{s+1}\}$; here cherry picking $(x, y)$ replaces a tree by the family of the
nonempty sets $C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a cherry (two distinct
elements $x$ and $y$ whose singletons are clusters, every other cluster containing both or neither),
and does nothing otherwise.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2, with property (P))][linz2019attaching]
(not read; unverified), where the trees of $\mathcal P$ are to be reduced to the single vertex
$x_{s+1}$, and where cherry picking $(x, y)$ from a tree $T$ gives $T \setminus x$, obtained by
removing the leaf $x$ with the edge into it and then, when the former parent of $x$ is left with
one child, suppressing that parent (or, at the root, removing it with its remaining edge), when
$\{x, y\}$ is a cherry, a pair of leaves with the same parent, and leaves $T$ unchanged
otherwise. -/
def IsCherryPickingSequence (X : Finset ℕ) (P : Finset (Finset (Finset ℕ)))
    (pairs : List (ℕ × ℕ)) (last : ℕ) : Prop :=
  last ∈ X ∧ (∀ p ∈ pairs, p.1 ∈ X ∧ p.2 ∈ X) ∧ pairs.Pairwise (fun p q => q.2 ≠ p.1) ∧
    ∀ T ∈ P, pairs.foldl (fun U p => pickCherry p.1 p.2 U) T = {{last}}

/-- Whether a list of pairs with a last entry is a cherry-picking sequence for a given set of trees
is decidable, by deciding its defining conjunction. -/
instance instDecidableIsCherryPickingSequence (X : Finset ℕ) (P : Finset (Finset (Finset ℕ)))
    (pairs : List (ℕ × ℕ)) (last : ℕ) : Decidable (IsCherryPickingSequence X P pairs last) :=
  inferInstanceAs (Decidable (last ∈ X ∧ (∀ p ∈ pairs, p.1 ∈ X ∧ p.2 ∈ X) ∧
    pairs.Pairwise (fun p q => q.2 ≠ p.1) ∧
    ∀ T ∈ P, pairs.foldl (fun U p => pickCherry p.1 p.2 U) T = {{last}}))

/-- A list of pairs with a last entry is a cherry-picking sequence of $\mathcal P$ on $X$ exactly
when the last entry and both entries of every pair lie in $X$, no pair has as its second entry the
first entry of an earlier pair, and picking the pairs in order from each tree of $\mathcal P$ leaves
the family whose only cluster is the singleton of the last entry. -/
theorem isCherryPickingSequence_iff {X : Finset ℕ} {P : Finset (Finset (Finset ℕ))}
    {pairs : List (ℕ × ℕ)} {last : ℕ} :
    IsCherryPickingSequence X P pairs last ↔
      last ∈ X ∧ (∀ p ∈ pairs, p.1 ∈ X ∧ p.2 ∈ X) ∧ pairs.Pairwise (fun p q => q.2 ≠ p.1) ∧
        ∀ T ∈ P, pairs.foldl (fun U p => pickCherry p.1 p.2 U) T = {{last}} :=
  Iff.rfl

/-! ### Attaching leaves -/

/-- **Attaching a leaf.** Let $T$ be a rooted phylogenetic tree, given by its family of clusters
(the sets of leaves below its vertices), and $z$ an element of no cluster of $T$. A tree $T'$ is
obtained from $T$ by attaching the new leaf $z$ when, for some cluster $A$ of $T$, either the
clusters of $T'$ are $\{z\}$, $A \cup \{z\}$, the sets $C \cup \{z\}$ for the clusters $C$ of $T$
with $A \subsetneq C$, and the other clusters of $T$, or $|A| \ge 2$ and the clusters of $T'$ are
$\{z\}$, the sets $C \cup \{z\}$ for the clusters $C$ of $T$ with $A \subseteq C$, and the other
clusters of $T$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified),
where a new leaf $z$ is attached to a tree in one of three ways: placing a new vertex inside an edge
and hanging $z$ from it, putting a new root above the old one with the old root and $z$ as its
children, or hanging $z$ from an interior vertex. -/
def AttachesLeaf (T T' : Finset (Finset ℕ)) (z : ℕ) : Prop :=
  (∀ C ∈ T, z ∉ C) ∧ ∃ A ∈ T,
    T' = insert {z} (insert (insert z A) (T.image fun C => if A ⊂ C then insert z C else C)) ∨
      (1 < A.card ∧ T' = insert {z} (T.image fun C => if A ⊆ C then insert z C else C))

/-- $T'$ is obtained from $T$ by attaching the new leaf $z$ exactly when $z$ lies in no cluster of
$T$ and, for some cluster $A$ of $T$, either $T'$ consists of $\{z\}$, $A \cup \{z\}$ and the
clusters of $T$ with $z$ added to those strictly containing $A$, or $|A| \ge 2$ and $T'$ consists of
$\{z\}$ and the clusters of $T$ with $z$ added to those containing $A$. -/
theorem attachesLeaf_iff {T T' : Finset (Finset ℕ)} {z : ℕ} :
    AttachesLeaf T T' z ↔
      (∀ C ∈ T, z ∉ C) ∧ ∃ A ∈ T,
        T' = insert {z} (insert (insert z A) (T.image fun C => if A ⊂ C then insert z C else C)) ∨
          (1 < A.card ∧ T' = insert {z} (T.image fun C => if A ⊆ C then insert z C else C)) :=
  Iff.rfl

/-- **Attaching a set of leaves.** For rooted phylogenetic trees $T$ and $T'$, each given by its
family of clusters (the sets of leaves below its vertices), and a finite set $Z$: $T'$ is obtained
from $T$ by attaching $Z$ when the elements of $Z$ are attached in turn, in some order, each as a
new leaf of the tree obtained so far, where a new leaf $z$ is attached to a tree by choosing a
cluster $A$ and adding $z$ to the clusters strictly containing $A$, together with the new clusters
$A \cup \{z\}$ and $\{z\}$, or, when $|A| \ge 2$, adding $z$ to the clusters containing $A$,
together with the new cluster $\{z\}$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified),
where attaching $Z$ attaches its elements in turn, each as a new leaf, and where a new leaf $z$ is
attached to a tree in one of three ways: placing a new vertex inside an edge and hanging $z$ from
it, putting a new root above the old one with the old root and $z$ as its children, or hanging $z$
from an interior vertex. -/
inductive AttachesLeaves : Finset (Finset ℕ) → Finset ℕ → Finset (Finset ℕ) → Prop where
  /-- Attaching the empty set leaves a tree unchanged. -/
  | nil (T : Finset (Finset ℕ)) : AttachesLeaves T ∅ T
  /-- Attach the new leaf `z`, then the elements of `Z`. -/
  | cons {T U T' : Finset (Finset ℕ)} {z : ℕ} {Z : Finset ℕ} (hz : z ∉ Z)
      (first : AttachesLeaf T U z) (rest : AttachesLeaves U Z T') :
      AttachesLeaves T (insert z Z) T'

/-- **Attaching a set of leaves to a set of trees.** For finite sets $\mathcal P$ and $\mathcal P'$
of rooted phylogenetic trees, each tree given by its family of clusters (the sets of leaves below
its vertices), and a finite set $Z$: $\mathcal P'$ is obtained from $\mathcal P$ by attaching $Z$
when $\mathcal P' = \{T_Z : T \in \mathcal P\}$ for trees $T_Z$ obtained from the trees
$T \in \mathcal P$ by attaching the elements of $Z$ in turn, each as a new leaf of the tree obtained
so far, where a new leaf $z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the
clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or,
when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified),
where attaching $Z$ to a set of trees attaches $Z$ to each tree, and where a new leaf $z$ is
attached to a tree in one of three ways: placing a new vertex inside an edge and hanging $z$ from
it, putting a new root above the old one with the old root and $z$ as its children, or hanging $z$
from an interior vertex. -/
def AttachesLeavesToAll (P P' : Finset (Finset (Finset ℕ))) (Z : Finset ℕ) : Prop :=
  ∃ f : Finset (Finset ℕ) → Finset (Finset ℕ), (∀ T ∈ P, AttachesLeaves T Z (f T)) ∧
    P' = P.image f

/-- $\mathcal P'$ is obtained from $\mathcal P$ by attaching $Z$ exactly when some map $f$ sends
each tree $T$ of $\mathcal P$ to a tree obtained from $T$ by attaching $Z$, and $\mathcal P'$ is the
image of $\mathcal P$ under $f$. -/
theorem attachesLeavesToAll_iff {P P' : Finset (Finset (Finset ℕ))} {Z : Finset ℕ} :
    AttachesLeavesToAll P P' Z ↔
      ∃ f : Finset (Finset ℕ) → Finset (Finset ℕ), (∀ T ∈ P, AttachesLeaves T Z (f T)) ∧
        P' = P.image f :=
  Iff.rfl

/-- **Leaf-added cherry-picking sequence.** Let $X$ and $Z$ be disjoint finite sets and $\mathcal P$
a finite set of rooted phylogenetic trees, each given by its family of clusters (the sets of leaves
below its vertices). A sequence $\sigma = (x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$, given by its
pairs and its last entry $x_{s+1}$, is a leaf-added cherry-picking sequence of $\mathcal P$ with the
set $Z$ of auxiliary leaves when it is a cherry-picking sequence, with entries in $X \cup Z$, of a
set of trees obtained from $\mathcal P$ by attaching the elements of $Z$ in turn to each tree as new
leaves: $x_i \ne y_j$ for all $1 \le i < j \le s$, and cherry picking
$(x_1, y_1), \dots, (x_s, y_s)$ in this order from each of these trees leaves the family whose only
cluster is $\{x_{s+1}\}$. Here a new leaf $z$ is attached to a tree by choosing a cluster $A$ and
adding $z$ to the clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$
and $\{z\}$, or, when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new
cluster $\{z\}$; and cherry picking $(x, y)$ replaces a tree by the family of the nonempty sets
$C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a cherry (two distinct elements $x$ and
$y$ whose singletons are clusters, every other cluster containing both or neither), and does nothing
otherwise.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified),
where a new leaf $z$ is attached to a tree in one of three ways: placing a new vertex inside an edge
and hanging $z$ from it, putting a new root above the old one with the old root and $z$ as its
children, or hanging $z$ from an interior vertex, and where cherry picking $(x, y)$ from a tree $T$
gives $T \setminus x$, obtained by removing the leaf $x$ with the edge into it and then, when the
former parent of $x$ is left with one child, suppressing that parent (or, at the root, removing it
with its remaining edge), when $\{x, y\}$ is a cherry, a pair of leaves with the same parent, and
leaves $T$ unchanged otherwise. -/
def IsLeafAddedCherryPickingSequence (X : Finset ℕ) (P : Finset (Finset (Finset ℕ)))
    (Z : Finset ℕ) (pairs : List (ℕ × ℕ)) (last : ℕ) : Prop :=
  Disjoint X Z ∧ ∃ P' : Finset (Finset (Finset ℕ)), AttachesLeavesToAll P P' Z ∧
    IsCherryPickingSequence (X ∪ Z) P' pairs last

/-- A list of pairs with a last entry is a leaf-added cherry-picking sequence of $\mathcal P$ on $X$
with the auxiliary leaves $Z$ exactly when $X$ and $Z$ are disjoint and it is a cherry-picking
sequence on $X \cup Z$ of some set of trees obtained from $\mathcal P$ by attaching $Z$. -/
theorem isLeafAddedCherryPickingSequence_iff {X : Finset ℕ} {P : Finset (Finset (Finset ℕ))}
    {Z : Finset ℕ} {pairs : List (ℕ × ℕ)} {last : ℕ} :
    IsLeafAddedCherryPickingSequence X P Z pairs last ↔
      Disjoint X Z ∧ ∃ P' : Finset (Finset (Finset ℕ)), AttachesLeavesToAll P P' Z ∧
        IsCherryPickingSequence (X ∪ Z) P' pairs last :=
  Iff.rfl

/-! ### Binary refinements -/

/-- **Binary refinement of a rooted phylogenetic tree.** Let $X$ be a finite set, $T$ a rooted
phylogenetic tree with leaf set $X$, given by its family of clusters (the sets of leaves below its
vertices), and $T'$ a rooted binary phylogenetic tree whose leaf set is $X$, given by a planar
drawing whose leaves are labelled bijectively by $X$. Then $T'$ is a binary refinement of $T$ when
every cluster of $T$ is a cluster of $T'$: the set of labels on the leaves of the subtree of $T'$
rooted at one of its nodes.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified),
where a refinement of $T$ is a tree that gives $T$ when some, possibly none, of its internal edges
are contracted, and a binary refinement is a binary one. -/
def IsBinaryRefinement {X : Finset ℕ} (T' : PlaneTree.On X) (T : Finset (Finset ℕ)) : Prop :=
  ∀ C ∈ T, ∃ p ∈ T'.val.nodes, (T'.val.subtreeAt p).map (fun s => s.leaves.toFinset) = some C

/-- A planar binary tree $T'$ with leaf set $X$ is a binary refinement of $T$ exactly when every
cluster of $T$ is the set of labels on the leaves of the subtree of $T'$ at some node of $T'$. -/
theorem isBinaryRefinement_iff {X : Finset ℕ} {T' : PlaneTree.On X} {T : Finset (Finset ℕ)} :
    IsBinaryRefinement T' T ↔
      ∀ C ∈ T, ∃ p ∈ T'.val.nodes, (T'.val.subtreeAt p).map (fun s => s.leaves.toFinset) = some C :=
  Iff.rfl

/-! ### Displaying a tree and the four minima -/

/-- **Display of a rooted phylogenetic tree by a phylogenetic network.** Let $X$ be a finite set of
natural numbers, $N$ a phylogenetic network whose leaves are labelled by natural numbers, and $T$ a
rooted phylogenetic tree with leaf set $X$, given by its clusters (the sets of leaves below its
vertices). Then $N$ displays $T$ when some binary refinement $T'$ of $T$ (a rooted binary
phylogenetic tree whose leaf set is $X$ and of which every cluster of $T$ is a cluster) embeds in
$N$: the vertices of $T'$ map to vertices of $N$, each leaf to the leaf of $N$ with the same label,
and the edges of $T'$ to directed paths of $N$ from the image of their upper end to the image of
their lower end, no two paths sharing an edge.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified),
where $N$ displays $T$ when removing edges of $N$, its leaves outside $X$ and the vertices thereby
left without children, and then suppressing the vertices with one parent and one child, yields a
binary refinement of $T$ (a binary tree that gives $T$ when some, possibly none, of its internal
edges are contracted). -/
def DisplaysTree (N : Network) (X : Finset ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∃ T' : PlaneTree.On X, IsBinaryRefinement T' T ∧ Displays N T'.val

/-- A network displays a tree with leaf set $X$ exactly when it displays, in the sense of
`Displays`, some binary refinement of the tree with leaf set $X$. -/
theorem displaysTree_iff {N : Network} {X : Finset ℕ} {T : Finset (Finset ℕ)} :
    DisplaysTree N X T ↔ ∃ T' : PlaneTree.On X, IsBinaryRefinement T' T ∧ Displays N T'.val :=
  Iff.rfl

/-- **Hybridisation numbers of the tree-child networks displaying a set of trees.** Let
$X = \{0, \dots, n - 1\}$ and $\mathcal P$ a finite set of rooted phylogenetic $X$-trees, not
necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a leaf has at
least two children), each given by its family of clusters, the sets of leaves below its vertices:
nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or disjoint. A
phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose root has
out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are labelled
bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or in-degree at
least $2$ and out-degree $1$; for $n = 1$ it is the single leaf. It is tree-child when every vertex
with a child has a child of in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary
refinement of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of $T$ is a
cluster) embeds in it, the edges of the refinement going to directed paths without common edges and
its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$.

This is the set of the hybridisation numbers $h(N)$ of the tree-child networks $N$ on $X$ that
display every tree of $\mathcal P$; its least element, when there is one, is
$h_{\mathrm{tc}}(\mathcal P)$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified),
where for $|X| = 1$ the single vertex is allowed in addition to the networks satisfying these
conditions. -/
def treeChildHybridizationNumbers (n : ℕ) (P : Finset (Finset (Finset ℕ))) : Set ℕ :=
  {h | ∃ N : Network, IsNetwork n N ∧ TreeChild N ∧
    (∀ T ∈ P, DisplaysTree N (Finset.range n) T) ∧ hybridization N = h}

/-- A number $h$ lies in `treeChildHybridizationNumbers n P` exactly when some tree-child network
on the leaves $0, \dots, n - 1$ displays every tree of $\mathcal P$ and has hybridisation number
$h$. -/
theorem mem_treeChildHybridizationNumbers {n : ℕ} {P : Finset (Finset (Finset ℕ))} {h : ℕ} :
    h ∈ treeChildHybridizationNumbers n P ↔ ∃ N : Network, IsNetwork n N ∧ TreeChild N ∧
      (∀ T ∈ P, DisplaysTree N (Finset.range n) T) ∧ hybridization N = h :=
  Iff.rfl

/-- **Hybridisation numbers of the phylogenetic networks displaying a set of trees.** Let
$X = \{0, \dots, n - 1\}$ and $\mathcal P$ a finite set of rooted phylogenetic $X$-trees, not
necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a leaf has at
least two children), each given by its family of clusters, the sets of leaves below its vertices:
nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or disjoint. A
phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose root has
out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are labelled
bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or in-degree at
least $2$ and out-degree $1$; for $n = 1$ it is the single leaf. It displays a tree $T$ with leaf
set $X$ when some binary refinement of $T$ (a rooted binary tree with leaf set $X$ of which every
cluster of $T$ is a cluster) embeds in it, the edges of the refinement going to directed paths
without common edges and its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$.

This is the set of the hybridisation numbers $h(N)$ of the phylogenetic networks $N$ on $X$ that
display every tree of $\mathcal P$; its least element, when there is one, is $h(\mathcal P)$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified),
where for $|X| = 1$ the single vertex is allowed in addition to the networks satisfying these
conditions. -/
def hybridizationNumbers (n : ℕ) (P : Finset (Finset (Finset ℕ))) : Set ℕ :=
  {h | ∃ N : Network, IsNetwork n N ∧ (∀ T ∈ P, DisplaysTree N (Finset.range n) T) ∧
    hybridization N = h}

/-- A number $h$ lies in `hybridizationNumbers n P` exactly when some phylogenetic network on the
leaves $0, \dots, n - 1$ displays every tree of $\mathcal P$ and has hybridisation number $h$. -/
theorem mem_hybridizationNumbers {n : ℕ} {P : Finset (Finset (Finset ℕ))} {h : ℕ} :
    h ∈ hybridizationNumbers n P ↔ ∃ N : Network, IsNetwork n N ∧
      (∀ T ∈ P, DisplaysTree N (Finset.range n) T) ∧ hybridization N = h :=
  Iff.rfl

/-- **Weights of the cherry-picking sequences of a set of trees.** Let $X = \{0, \dots, n - 1\}$ and
$\mathcal P$ a finite set of rooted phylogenetic $X$-trees, not necessarily binary (rooted trees
with leaf set $X$ in which every vertex other than a leaf has at least two children), each given by
its family of clusters, the sets of leaves below its vertices: nonempty subsets of $X$, among them
$X$ and every singleton, any two of them nested or disjoint. A cherry-picking sequence of
$\mathcal P$ is a sequence $(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ with entries in $X$ and
$x_i \ne y_j$ for all $1 \le i < j \le s$ such that cherry picking the pairs in this order from each
tree of $\mathcal P$ leaves the family whose only cluster is $\{x_{s+1}\}$, where cherry picking
$(x, y)$ replaces a tree by the family of the nonempty sets $C \setminus \{x\}$ for its clusters $C$
when $\{x, y\}$ is a cherry (two distinct elements $x$ and $y$ whose singletons are clusters, every
other cluster containing both or neither), and does nothing otherwise; its weight is $s + 1 - |X|$.

This is the set of the weights of the cherry-picking sequences of $\mathcal P$; its least element,
when there is one, is $s(\mathcal P)$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified). -/
def cherryPickingWeights (n : ℕ) (P : Finset (Finset (Finset ℕ))) : Set ℤ :=
  {w | ∃ S : Sequence, IsCherryPickingSequence (Finset.range n) P S.pairs S.terminal ∧
    weight n S = w}

/-- An integer $w$ lies in `cherryPickingWeights n P` exactly when some sequence is a
cherry-picking sequence of $\mathcal P$ on the leaves $0, \dots, n - 1$ and has weight $w$ on $n$
taxa. -/
theorem mem_cherryPickingWeights {n : ℕ} {P : Finset (Finset (Finset ℕ))} {w : ℤ} :
    w ∈ cherryPickingWeights n P ↔ ∃ S : Sequence,
      IsCherryPickingSequence (Finset.range n) P S.pairs S.terminal ∧ weight n S = w :=
  Iff.rfl

/-- **Weights of the leaf-added cherry-picking sequences of a set of trees.** Let
$X = \{0, \dots, n - 1\}$ and $\mathcal P$ a finite set of rooted phylogenetic $X$-trees, not
necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a leaf has at
least two children), each given by its family of clusters, the sets of leaves below its vertices:
nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or disjoint. A
cherry-picking sequence of $\mathcal P$ is a sequence $(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$
with entries in $X$ and $x_i \ne y_j$ for all $1 \le i < j \le s$ such that cherry picking the pairs
in this order from each tree of $\mathcal P$ leaves the family whose only cluster is $\{x_{s+1}\}$,
where cherry picking $(x, y)$ replaces a tree by the family of the nonempty sets $C \setminus \{x\}$
for its clusters $C$ when $\{x, y\}$ is a cherry (two distinct elements $x$ and $y$ whose singletons
are clusters, every other cluster containing both or neither), and does nothing otherwise; its
weight is $s + 1 - |X|$. For a finite set $Z$ of auxiliary leaves disjoint from $X$, a leaf-added
cherry-picking sequence of $\mathcal P$ is a cherry-picking sequence, with entries in $X \cup Z$, of
a set of trees obtained from $\mathcal P$ by attaching the elements of $Z$ in turn to each tree as
new leaves, where a new leaf $z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to
the clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or,
when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$;
its weight is $s + 1 - (|X| + |Z|)$.

This is the set of the weights of the leaf-added cherry-picking sequences of $\mathcal P$, over all
finite sets $Z$ disjoint from $X$; its least element, when there is one, is $s_+(\mathcal P)$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§2)][linz2019attaching] (not read; unverified). -/
def leafAddedCherryPickingWeights (n : ℕ) (P : Finset (Finset (Finset ℕ))) : Set ℤ :=
  {w | ∃ (Z : Finset ℕ) (S : Sequence),
    IsLeafAddedCherryPickingSequence (Finset.range n) P Z S.pairs S.terminal ∧
      weight (n + Z.card) S = w}

/-- An integer $w$ lies in `leafAddedCherryPickingWeights n P` exactly when, for some finite set
$Z$, some sequence is a leaf-added cherry-picking sequence of $\mathcal P$ on the leaves
$0, \dots, n - 1$ with the auxiliary leaves $Z$ and has weight $w$ on $n + |Z|$ taxa. -/
theorem mem_leafAddedCherryPickingWeights {n : ℕ} {P : Finset (Finset (Finset ℕ))} {w : ℤ} :
    w ∈ leafAddedCherryPickingWeights n P ↔ ∃ (Z : Finset ℕ) (S : Sequence),
      IsLeafAddedCherryPickingSequence (Finset.range n) P Z S.pairs S.terminal ∧
        weight (n + Z.card) S = w :=
  Iff.rfl

/-! ### MINIMUM TREE-CHILD HYBRIDISATION -/

/-- **An instance of MINIMUM TREE-CHILD HYBRIDISATION.** The number $n$ of leaves, which are
$0, \dots, n - 1$, the trees, each given by the list of its clusters (the sets of leaves below its
vertices), each cluster a list of leaves, and the bound $k$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified). -/
abbrev MinimumTreeChildHybridizationInstance := ℕ × List (List (List ℕ)) × ℕ

/-- **The family of sets given by a list of lists.** The finite family of sets that a list of lists
of natural numbers denotes, each list taken as the set of its entries.

Source: derived here. -/
def clusterSet (T : List (List ℕ)) : Finset (Finset ℕ) :=
  (T.map List.toFinset).toFinset

/-- `clusterSet T` is the finite family of the sets of entries of the lists in `T`. -/
theorem clusterSet_def (T : List (List ℕ)) : clusterSet T = (T.map List.toFinset).toFinset := by
  rw [clusterSet]

/-- **Well-formed instances of MINIMUM TREE-CHILD HYBRIDISATION.** An instance with $n$ leaves,
trees $T_1, \dots, T_r$ given by lists of clusters, and bound $k$ is well formed when $n \ge 1$, the
clusters of each $T_i$ are those of a rooted phylogenetic tree with leaf set
$X = \{0, \dots, n - 1\}$ (nonempty subsets of $X$, including $X$ and every singleton, any two
nested or disjoint), and $k \ge 1$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified). -/
def WellFormed (i : MinimumTreeChildHybridizationInstance) : Prop :=
  0 < i.1 ∧ (∀ T ∈ i.2.1, IsHierarchy (Finset.range i.1) (clusterSet T)) ∧ 0 < i.2.2

/-- An instance is well formed exactly when it has at least one leaf, the clusters of each of its
trees form a hierarchy on its leaves $0, \dots, n - 1$, and its bound is at least $1$. -/
theorem wellFormed_iff {i : MinimumTreeChildHybridizationInstance} :
    WellFormed i ↔
      0 < i.1 ∧ (∀ T ∈ i.2.1, IsHierarchy (Finset.range i.1) (clusterSet T)) ∧ 0 < i.2.2 :=
  Iff.rfl

/-- **Yes-instances of MINIMUM TREE-CHILD HYBRIDISATION.** For an instance with $n$ leaves, trees
$T_1, \dots, T_r$ given by lists of clusters (the sets of leaves below their vertices), and bound
$k$: some tree-child network $N$ on $X = \{0, \dots, n - 1\}$ displays every tree $T_i$ and has
$h(N) \le k$. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose
root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are
labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or
in-degree at least $2$ and out-degree $1$; for $n = 1$ it is the single leaf. It is tree-child when
every vertex with a child has a child of in-degree $1$. It displays a tree $T$ with leaf set $X$
when some binary refinement of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of
$T$ is a cluster) embeds in it, the edges of the refinement going to directed paths without common
edges and its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified),
where for $|X| = 1$ the single vertex is allowed in addition to the networks satisfying these
conditions. -/
def MinimumTreeChildHybridizationFeasible (i : MinimumTreeChildHybridizationInstance) : Prop :=
  ∃ N : Network, IsNetwork i.1 N ∧ TreeChild N ∧
    (∀ T ∈ i.2.1, DisplaysTree N (Finset.range i.1) (clusterSet T)) ∧ hybridization N ≤ i.2.2

/-- An instance is a yes-instance exactly when some tree-child network on its leaves
$0, \dots, n - 1$ displays each of its trees and has hybridisation number at most its bound. -/
theorem minimumTreeChildHybridizationFeasible_iff {i : MinimumTreeChildHybridizationInstance} :
    MinimumTreeChildHybridizationFeasible i ↔ ∃ N : Network, IsNetwork i.1 N ∧ TreeChild N ∧
      (∀ T ∈ i.2.1, DisplaysTree N (Finset.range i.1) (clusterSet T)) ∧ hybridization N ≤ i.2.2 :=
  Iff.rfl

open Classical in
/-- **MINIMUM TREE-CHILD HYBRIDISATION as a decision problem.** A bit string is accepted when it
decodes, under the canonical bitstring encoding, to a well-formed instance ($n \ge 1$ leaves
$0, \dots, n - 1$, rooted phylogenetic trees with this leaf set given by lists of their clusters,
and a bound $k \ge 1$) for which some tree-child network on these leaves displays every tree and has
hybridisation number at most $k$; bit strings that do not decode, and those that decode to malformed
instances, are rejected.

Source: [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the
hybridisation number for a set of phylogenies* (§1)][linz2019attaching] (not read; unverified). -/
noncomputable def minimumTreeChildHybridizationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumTreeChildHybridizationInstance) x with
  | some i => decide (WellFormed i ∧ MinimumTreeChildHybridizationFeasible i)
  | none => false

open Classical in
/-- The decision problem accepts a bit string exactly when the string decodes to an instance that is
well formed and a yes-instance; a string that decodes to no instance is rejected. -/
theorem minimumTreeChildHybridizationDec_def (x : List Bool) :
    minimumTreeChildHybridizationDec x =
      match MetaMathlibExt.BitstringEncoding.bitDecode
          (α := MinimumTreeChildHybridizationInstance) x with
      | some i => decide (WellFormed i ∧ MinimumTreeChildHybridizationFeasible i)
      | none => false := by
  rw [minimumTreeChildHybridizationDec]
  rfl

end Domains.Biology.Phylogenetics.LeafAddedCherryPicking
