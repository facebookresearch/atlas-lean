/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-!
# Sibling leaves and size bounds for tree-sibling time-consistent phylogenetic networks

The leaves are labelled by `Fin n`, with index `i` representing taxon `i + 1`.

## References

* [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
  tree-sibling phylogenetic networks* (§2, network definitions)
  (not read; unverified)][cardona2008distance]
-/

@[expose] public section

namespace WantedExt.Biology.TreeSiblingNetworkBoundsWanted

open Digraph.SecondNeighborhood (outDegree)
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
  (LeafLabelled LeafLabelledIso inDegree)

variable {V : Type*} {m n : ℕ}

-- A tree node has at most one parent.
@[nolint docBlame]
def IsTreeNode [Finite V] (G : Digraph V) (v : V) : Prop :=
  inDegree G v ≤ 1

-- A hybrid node has at least two parents.
@[nolint docBlame]
def IsHybridNode [Finite V] (G : Digraph V) (v : V) : Prop :=
  2 ≤ inDegree G v

-- Two distinct vertices are siblings if they have a common parent.
@[nolint docBlame]
def AreSiblings (G : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ p, G.Adj p u ∧ G.Adj p v

-- The tree node `v` is a quasi-sibling of the tree node `u` when the parent of `v` is
-- hybrid and is a sibling of `u`.
@[nolint docBlame]
def IsQuasiSibling [Finite V] (G : Digraph V) (v u : V) : Prop :=
  IsTreeNode G v ∧ IsTreeNode G u ∧
    ∃ p, G.Adj p v ∧ IsHybridNode G p ∧ AreSiblings G p u

-- A phylogenetic network is a rooted DAG whose sinks are bijectively labelled. No tree node
-- has exactly one child. Each hybrid node has exactly one child, which is a tree node.
@[nolint docBlame]
def IsPhylogeneticNetwork (N : LeafLabelled m n) : Prop :=
  let (G, r, _) := N.val
  G.IsAcyclic ∧ (∀ v, Relation.ReflTransGen G.Adj r v) ∧
    (∀ v, IsTreeNode G v → outDegree G v ≠ 1) ∧
    (∀ v, IsHybridNode G v → outDegree G v = 1 ∧ ∃ w, G.Adj v w ∧ IsTreeNode G w)

-- Semi-binarity requires exactly two parents at every hybrid node.
@[nolint docBlame]
def IsSemiBinary [Finite V] (G : Digraph V) : Prop :=
  ∀ v, IsHybridNode G v → inDegree G v = 2

-- The tree-sibling condition requires every hybrid node to have at least one tree-node sibling.
@[nolint docBlame]
def IsTreeSibling [Finite V] (G : Digraph V) : Prop :=
  ∀ v, IsHybridNode G v → ∃ w, IsTreeNode G w ∧ AreSiblings G v w

-- A consistent time assignment has time zero at the root, holds time fixed on each arc
-- entering a hybrid node, and strictly increases time on each arc entering a tree node.
@[nolint docBlame]
def IsTimeConsistent [Finite V] (G : Digraph V) (r : V) : Prop :=
  ∃ τ : V → ℕ, τ r = 0 ∧ ∀ u v, G.Adj u v →
    (IsHybridNode G v → τ u = τ v) ∧ (IsTreeNode G v → τ u < τ v)

-- A semi-binary, tree-sibling, time-consistent phylogenetic network (sbTSTC).
@[nolint docBlame]
def IsSbTSTC (N : LeafLabelled m n) : Prop :=
  IsPhylogeneticNetwork N ∧ IsSemiBinary N.val.1 ∧ IsTreeSibling N.val.1 ∧
    IsTimeConsistent N.val.1 N.val.2.1

-- The number of hybrid nodes.
@[nolint docBlame]
noncomputable def hybridCount [Finite V] (G : Digraph V) : ℕ :=
  Nat.card {v : V // IsHybridNode G v}

-- The number of tree nodes that are not leaves, including the root if it is not a leaf.
@[nolint docBlame]
noncomputable def internalTreeCount [Finite V] (G : Digraph V) : ℕ :=
  Nat.card {v : V // IsTreeNode G v ∧ outDegree G v ≠ 0}

-- The isomorphism classes of sbTSTC networks on `n` fixed leaf labels. Vertices are numbered
-- on `Fin m` for each possible size `m`; isomorphisms preserve the arcs, root and leaf labels.
@[nolint docBlame]
def SbTSTCClasses (n : ℕ) : Type :=
  Σ m : ℕ, Quot fun P Q : {N : LeafLabelled m n // IsSbTSTC N} => LeafLabelledIso P.val Q.val

/-- **Sibling leaves and sharp node-count bounds.** A phylogenetic network on $1, \ldots, n$
is a finite directed acyclic graph in which the root reaches every vertex and the leaves
(the sinks) are bijectively labelled. Tree nodes have at most one parent and never have
exactly one child. Hybrid nodes have at least two parents and exactly one child, which is a
tree node.

Distinct vertices with a common parent are siblings. A tree node `j` is a quasi-sibling of a
tree node `i` if the parent of `j` is hybrid and is a sibling of `i`. A network is sbTSTC if
each hybrid node has exactly two parents and a tree-node sibling, and there is a natural-number
time assignment that is zero at the root, unchanged along arcs entering hybrid nodes, and
strictly increasing along arcs entering tree nodes.

Cardona, Llabrés, Rosselló and Valiente state that every sbTSTC network with more than one leaf
has distinct leaves `i, j` with `j` a sibling or quasi-sibling of `i`. In an sbTSTC network with
$n$ leaves, let $h$ count hybrid nodes and $t$ count non-leaf tree nodes. If $n \le 2$, then
$h = 0$ and $t = n - 1$. If $n \ge 3$, then $h \le 2n - 4$ and $t \le 3n - 6$. For each
such $n$, some sbTSTC network with $n$ leaves attains the hybrid-node bound and some sbTSTC
network with $n$ leaves attains the internal-tree-node bound. The authors report finitely many
such networks on each fixed leaf set, up to isomorphisms preserving arcs, the root and leaf
labels. The counts for $n = 1, 2, 3, 4, 5$ are $1, 1, 10, 444, 61176$, respectively.

Source: [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *A distance metric for a class of
tree-sibling phylogenetic networks* (§2, Lemma 1, Proposition 2, Example 1, Table 1)
(not read; unverified)][cardona2008distance]. -/
theorem_wanted sibling_or_quasi_sibling_leaves_and_node_count_bounds :
    (∀ (m n : ℕ) (N : LeafLabelled m n), IsSbTSTC N → 1 < n →
      let G := N.val.1
      let leaf := N.val.2.2
      ∃ i j : Fin n, i ≠ j ∧
        (AreSiblings G (leaf i) (leaf j) ∨ IsQuasiSibling G (leaf j) (leaf i))) ∧
    (∀ (m n : ℕ) (N : LeafLabelled m n), IsSbTSTC N →
      let h := hybridCount N.val.1
      let t := internalTreeCount N.val.1
      (n ≤ 2 → h = 0 ∧ t = n - 1) ∧
      (3 ≤ n → h ≤ 2 * n - 4 ∧ t ≤ 3 * n - 6)) ∧
    (∀ n ≥ 3,
      (∃ (m : ℕ) (N : LeafLabelled m n), IsSbTSTC N ∧ hybridCount N.val.1 = 2 * n - 4) ∧
      (∃ (m : ℕ) (N : LeafLabelled m n), IsSbTSTC N ∧ internalTreeCount N.val.1 = 3 * n - 6)) ∧
    (∀ n, Finite (SbTSTCClasses n)) ∧
    Nat.card (SbTSTCClasses 1) = 1 ∧ Nat.card (SbTSTCClasses 2) = 1 ∧
    Nat.card (SbTSTCClasses 3) = 10 ∧ Nat.card (SbTSTCClasses 4) = 444 ∧
    Nat.card (SbTSTCClasses 5) = 61176

end WantedExt.Biology.TreeSiblingNetworkBoundsWanted
