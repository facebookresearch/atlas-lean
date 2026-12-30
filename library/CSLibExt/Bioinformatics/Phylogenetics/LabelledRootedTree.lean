/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Set.Card

/-!
# Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance

A rooted tree on the labels `Fin n` is a finite rooted tree, with its edges directed from parent to
child, whose leaves carry the labels, one label on each leaf and each label on exactly one leaf, and
whose internal vertices have at least two children each. The clade of a vertex is the set of labels
of the leaves below it, the clades of the internal vertices are the nontrivial clades, and the
Robinson–Foulds distance of two such trees counts the nontrivial clades of each tree that are not
nontrivial clades of the other.

## Main definitions

* `Cslib.Bioinformatics.Phylogenetics.LabelledRootedTree`: rooted trees on labelled leaves.
* `Cslib.Bioinformatics.Phylogenetics.LabelledRootedTree.clade`: the clade of a vertex.
* `Cslib.Bioinformatics.Phylogenetics.LabelledRootedTree.nontrivialClades`: the nontrivial clades.
* `Cslib.Bioinformatics.Phylogenetics.LabelledRootedTree.rfDistance`: the Robinson–Foulds distance
  of two rooted trees on the same labels.

## Implementation notes

A tree is a digraph `Digraph.IsRootedTree` on a finite vertex type, and the labels
$[n] = \{1, \ldots, n\}$ are the elements of `Fin n`. The two trees compared by `rfDistance` may
have different vertex types. `Cslib.Bioinformatics.Phylogenetics.Splits` has hierarchies on a
finite set (`IsHierarchy`) and the Robinson–Foulds distance of unrooted binary trees (`rfDist`).

## References

* S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, *A linear time solution to the labeled
  Robinson–Foulds distance problem*, Systematic Biology 71 (2022), 1391–1403: Notation and
  Concepts, p. 1392; The Robinson–Foulds distance (RF), pp. 1392–1393.
-/

public section

namespace Cslib.Bioinformatics.Phylogenetics

/-- **Rooted tree on labelled leaves.** A rooted tree on the labels `Fin n`, standing for
$[n] = \{1, \ldots, n\}$, with a finite vertex type `V`: a digraph on `V` that is a finite rooted
tree at its root, with its edges directed from parent to child, together with the leaf carrying
each label, such that distinct labels are carried by distinct leaves (so each leaf carries exactly
one label), the leaves (the vertices with no child) are exactly the vertices carrying a label, and
every internal vertex (a vertex with at least one child) has at least two children.

Source: S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, *A linear time solution to the
labeled Robinson–Foulds distance problem*, Systematic Biology 71 (2022), 1391–1403, Notation
and Concepts, p. 1392, for trees on a label set and the convention that internal vertices other
than the root have degree at least three and the root at least two; the form with edges directed
from parent to child is as on the ATLAS roadmap page *Rooted trees on labelled leaves, their clades
and the Robinson–Foulds distance*. -/
structure LabelledRootedTree (n : ℕ) (V : Type*) [Finite V] where
  /-- The edges of the tree, directed from parent to child. -/
  graph : Digraph V
  /-- The root of the tree. -/
  root : V
  /-- The digraph is a rooted tree at `root`. -/
  isRootedTree : graph.IsRootedTree root
  /-- The leaf carrying each label. -/
  leaf : Fin n → V
  /-- Distinct labels are carried by distinct leaves. -/
  leaf_injective : Function.Injective leaf
  /-- A vertex has no child exactly when it carries a label. -/
  forall_not_adj_iff : ∀ v, (∀ w, ¬ graph.Adj v w) ↔ v ∈ Set.range leaf
  /-- Every vertex with a child has two distinct children. -/
  exists_two_children : ∀ v, (∃ w, graph.Adj v w) →
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ graph.Adj v w₁ ∧ graph.Adj v w₂

namespace LabelledRootedTree

variable {n : ℕ} {V : Type*} [Finite V]

/-- **Clade of a vertex.** The clade $C(v)$ of a vertex `v` of a rooted tree `T` on the labels
`Fin n` is the set of labels whose leaves are descendants of `v`, where `v` counts as a descendant
of itself.

Source: S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, *A linear time solution to the
labeled Robinson–Foulds distance problem*, Systematic Biology 71 (2022), 1391–1403, Notation
and Concepts, p. 1392, where the clades are the leaf sets of subtrees. -/
noncomputable def clade (T : LabelledRootedTree n V) (v : V) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Relation.ReflTransGen T.graph.Adj v (T.leaf i)

/-- **Nontrivial clades.** The set $\mathcal N(T)$ of nontrivial clades of a rooted tree `T` on
the labels `Fin n`: the clades of its internal vertices, the vertices with at least one child.

Source: as on the ATLAS roadmap page *Rooted trees on labelled leaves, their clades and the
Robinson–Foulds distance*, the rooted form of the nontrivial bipartitions of S. Briand,
C. Dessimoz, N. El-Mabrouk and Y. Nevers, *A linear time solution to the labeled Robinson–Foulds
distance problem*, Systematic Biology 71 (2022), 1391–1403, Notation and Concepts, p. 1392. -/
def nontrivialClades (T : LabelledRootedTree n V) : Set (Finset (Fin n)) :=
  {C | ∃ v, (∃ w, T.graph.Adj v w) ∧ T.clade v = C}

/-- **Robinson–Foulds distance of rooted trees.** For rooted trees $T_1$ and $T_2$ on the labels
`Fin n`, possibly with different vertex types, the number
$|\mathcal N(T_1) \setminus \mathcal N(T_2)| + |\mathcal N(T_2) \setminus \mathcal N(T_1)|$ of
nontrivial clades of each tree that are not nontrivial clades of the other.

Source: S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, *A linear time solution to the
labeled Robinson–Foulds distance problem*, Systematic Biology 71 (2022), 1391–1403, The
Robinson–Foulds distance (RF), pp. 1392–1393, where it is
$|B(T) \setminus B(T')| + |B(T') \setminus B(T)|$ for the sets $B$ of nontrivial bipartitions of
two unrooted trees; the form with nontrivial clades of rooted trees is as on the ATLAS roadmap
page *Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance*. -/
noncomputable def rfDistance {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (T₁ : LabelledRootedTree n V₁) (T₂ : LabelledRootedTree n V₂) : ℕ :=
  (T₁.nontrivialClades \ T₂.nontrivialClades).ncard +
    (T₂.nontrivialClades \ T₁.nontrivialClades).ncard

/-- A label lies in the clade of `v` exactly when its leaf is a descendant of `v`. -/
theorem mem_clade (T : LabelledRootedTree n V) (v : V) (i : Fin n) :
    i ∈ T.clade v ↔ Relation.ReflTransGen T.graph.Adj v (T.leaf i) := by
  classical
  rw [clade]
  simp

/-- A set of labels is a nontrivial clade exactly when it is the clade of a vertex with a
child. -/
theorem mem_nontrivialClades (T : LabelledRootedTree n V) (C : Finset (Fin n)) :
    C ∈ T.nontrivialClades ↔ ∃ v, (∃ w, T.graph.Adj v w) ∧ T.clade v = C := by
  rw [nontrivialClades, Set.mem_ofPred_eq]

/-- The Robinson–Foulds distance of `T₁` and `T₂` is the number of nontrivial clades of `T₁` that
are not nontrivial clades of `T₂` plus the number of nontrivial clades of `T₂` that are not
nontrivial clades of `T₁`. -/
theorem rfDistance_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (T₁ : LabelledRootedTree n V₁) (T₂ : LabelledRootedTree n V₂) :
    rfDistance T₁ T₂ = (T₁.nontrivialClades \ T₂.nontrivialClades).ncard +
      (T₂.nontrivialClades \ T₁.nontrivialClades).ncard := by
  rw [rfDistance]

end LabelledRootedTree

end Cslib.Bioinformatics.Phylogenetics
