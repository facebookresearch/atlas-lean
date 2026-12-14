/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Extension space of a tree in BHV tree space

A metric phylogenetic tree is recorded here by its weighted split system: a nonnegative weight
on each split of the leaf set, supported on a pairwise compatible set, as
`Domains/Biology/ComputationalBiology/PhylogeneticTreeSpaceDefs.lean` records a point of
`TreeSpace n`. Compatibility is main's
`Cslib.Bioinformatics.Phylogenetics.Splits.Compatible`.

That module fixes the leaf set `Fin (n + 1)` and names each split by the side avoiding leaf
`0`. Here the leaf set is an arbitrary `Fintype`, because the source compares a tree on `L`
with trees on a larger set, and the naming convention is carried by `IsRootedOn`: the weights
of the tree on `L` are supported on nonempty subsets of `L` avoiding a chosen `r ∈ L`, so each
split of `L` has exactly one name. Without canonical names
the distance-preimage equivalence can fail: a split of `L` would have several names, and asking
for positive weight on each of them can be a condition that no tree satisfies.

Tree dimensionality reduction to `L` is the passage to the induced subtree. The source's
Proposition 2.5 states it on distances — the additive distance matrix of the reduced tree is
the `L × L` submatrix of the original — and that is the form used here, so that reduction is
defined without the projection matrix and the statements have content.

On splits, reduction projects `P` to `P ∩ L` and **discards** the projection when one side is
empty. `ExtensionEquation` is the source's system `M x = w`. A discarded split appears in no
equation, so its weight is free; these include the pendant edges of the removed leaves.

## What is stated here, and what is not

The graph page carries the source's Results 1 to 6. This module states Result 2
(`inConnectionSpace_iff_reduces_onto`), Result 3 (`extensionSpace_eq_preimage`) and the
gluing identity of Result 4 (`extensionSpace_glues_on_shared_face`).

Result 1, the rest of Result 4 and Result 6 are not stated: they need a topology on the
grafting space, a dimension notion and the BHV metric at a variable leaf set, none of which
exists here. Result 5's topology count is the display on p. 16 citing Ren et al.,
arXiv:1708.02626, Theorem 2.1, and main carries it on its own page
(`af_f12f3b9a`); its time bounds need a machine model. The page therefore carries more than this
module states, and is left for an editor rather than linked to one declaration.

**A defect in the source.** Section 3.3.2 asserts that each column
of the projection matrix has a unique nonzero entry, and the note after Definition 3.9 that
the splits of the big tree are partitioned into `2n - 3` classes. Both contradict the discard
rule of Section 2: a pendant split of a removed leaf projects to an empty side and is
discarded, so its column is zero and it lies in no class. Neither assertion is used below; the
matrix is taken only as Section 3.3.2 defines it entrywise. The roadmap expansion allows zero
columns.

## References

* [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
  space* (§2, Definition 2.4 and Proposition 2.5; §3, Lemma 3.7, Definition 3.9 and
  Theorem 3.12; §3.3.2, the projection matrix; numbering of
  arXiv:1807.04235v1)][grindstaff2019representations]
-/

@[expose] public section

namespace WantedExt.Biology.BHVExtensionSpaceWanted

open Finset Cslib.Bioinformatics.Phylogenetics.Splits

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The split `P | Pᶜ` separates the leaves `a` and `b`.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§2, splits of a leaf set; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
def Separates (P : Finset V) (a b : V) : Prop := (a ∈ P) ≠ (b ∈ P)

instance (P : Finset V) (a b : V) : Decidable (Separates P a b) := by
  unfold Separates; infer_instance

/-- The additive distance between two leaves under a weighted split system: the total weight
of the splits separating them.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§2, the additive distance matrix of a metric tree; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
noncomputable def splitDist (x : Finset V → ℝ) (a b : V) : ℝ :=
  ∑ P : Finset V, if Separates P a b then x P else 0

/-- A weighted split system is a *tree weighting*: nonnegative, with pairwise compatible
support. These are ambient conditions on compatible weights, not by themselves the canonical support
of a tree: a positive weight on the empty set satisfies them. `TreeSpace` in
`Domains/Biology/ComputationalBiology/PhylogeneticTreeSpaceDefs.lean` also asks that the support
consists of thick sides avoiding leaf `0`. Compatibility is main's
`Cslib.Bioinformatics.Phylogenetics.Splits.Compatible`.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§2, Definition 2.2 and the correspondence between metric trees and weighted compatible
split systems; numbering of arXiv:1807.04235v1)][grindstaff2019representations]. -/
structure IsTreeWeighting (x : Finset V → ℝ) : Prop where
  /-- Every weight is nonnegative. -/
  nonneg : ∀ P, 0 ≤ x P
  /-- Two splits of positive weight are compatible. -/
  compatible : ∀ P Q, 0 < x P → 0 < x Q → Compatible P Q

/-- The weights of a tree on the leaf set `L` are *rooted at* `r ∈ L`: each split of `L` is
named by its side inside `L` that avoids `r`, which is nonempty. This is the convention of
`TreeSpace`, where `0` plays the part of `r`, and it makes the name of a split unique.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§2, splits of a leaf set; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]; the convention is main's. -/
def IsRootedOn (L : Finset V) (r : V) (w : Finset V → ℝ) : Prop :=
  r ∈ L ∧ ∀ P, 0 < w P → P ⊆ L ∧ r ∉ P ∧ P.Nonempty

/-- The tree on `L` is *binary*: every split of `L` compatible with all of its splits is
already one of them, so no edge can be resolved further. The source assumes this of its target tree
throughout its Section 3 (p. 8).

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3, the standing assumption that the target tree is binary, p. 8; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
def IsBinaryOn (L : Finset V) (r : V) (w : Finset V → ℝ) : Prop :=
  ∀ S ⊆ L, r ∉ S → S.Nonempty → (∀ S', 0 < w S' → Compatible S S') → 0 < w S

/-- A split is *proper for* `L` when both of its sides meet `L`; otherwise its projection onto
`L` has an empty side and the source discards it. This is main's
`Cslib.Bioinformatics.Phylogenetics.BranchLengthScore.Separates` with the whole leaf set.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§2, where a trace on `L` with an empty side is discarded; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
abbrev ProperFor (L P : Finset V) : Prop :=
  Cslib.Bioinformatics.Phylogenetics.BranchLengthScore.Separates univ L P

/-- The split `P` of the big leaf set reduces onto the split of `L` named by `P'`. Under
`IsRootedOn` the name is unique: the trace `P ∩ L` is either `P'` or its complement in `L`.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§2, the projection of a split onto a leaf set; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
def ReducesToSplit (L P P' : Finset V) : Prop :=
  ProperFor L P ∧ (P ∩ L = P' ∨ P ∩ L = L \ P')

instance (L P P' : Finset V) : Decidable (ReducesToSplit L P P') := by
  unfold ReducesToSplit; infer_instance

/-- The source's system `M x = w` on one orthant: the splits of the big tree that reduce onto
a given split of the target carry total weight equal to that split's weight.

A split that is discarded reduces onto no name, so it occurs in no equation and its weight is
free; those include the removed leaves' pendant edges. This is the matrix as Section 3.3.2 defines
it entrywise, not as its following sentence describes it.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3.3.2, the projection matrix and the system (1); numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
def ExtensionEquation (L : Finset V) (Q : Finset (Finset V)) (x w : Finset V → ℝ) : Prop :=
  ∀ P', 0 < w P' → ∑ P ∈ Q.filter (fun P => ReducesToSplit L P P'), x P = w P'

/-- The orthant's splits reduce onto exactly the target's splits: every proper split of the
orthant reduces onto **some** split of the target, and every split of the target is reached.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3, Lemma 3.7 and Definition 3.9; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
def InConnectionSpace (L : Finset V) (Q : Finset (Finset V)) (w : Finset V → ℝ) : Prop :=
  (∀ P', 0 < w P' → ∃ P ∈ Q, ReducesToSplit L P P') ∧
    ∀ P ∈ Q, ProperFor L P → ∃ P', 0 < w P' ∧ ReducesToSplit L P P'

/-- **Result 2 of the page, the source's Lemma 3.7 and Proposition 3.6.** For a **binary**
target tree, an orthant carries a tree reducing to the target exactly when its splits reduce
onto the target's splits.

The binary hypothesis is the source's standing assumption, not an addition.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3, Lemma 3.7 with Proposition 3.6; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
theorem_wanted inConnectionSpace_iff_reduces_onto
    (L : Finset V) (r : V) (Q : Finset (Finset V)) (w : Finset V → ℝ)
    (hw : IsTreeWeighting w) (hr : IsRootedOn L r w) (hbin : IsBinaryOn L r w)
    (hQ : ∀ P ∈ Q, ∀ P' ∈ Q, Compatible P P') :
    (∃ x : Finset V → ℝ, IsTreeWeighting x ∧ (∀ P, 0 < x P → P ∈ Q) ∧
        ∀ a ∈ L, ∀ b ∈ L, splitDist x a b = splitDist w a b) ↔
      InConnectionSpace L Q w

/-- **Result 3 of the page, the source's Theorem 3.12.** The extension space of the target is
its preimage under tree dimensionality reduction: a tree weighting lies in the extension space
of some orthant of the connection space exactly when it reduces to the target, where reduction
is read on additive distances between the leaves of `L`.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3, Theorem 3.12, with Proposition 2.5 for the distance form of reduction; numbering
of arXiv:1807.04235v1)][grindstaff2019representations]. -/
theorem_wanted extensionSpace_eq_preimage
    (L : Finset V) (r : V) (x w : Finset V → ℝ)
    (hx : IsTreeWeighting x) (hw : IsTreeWeighting w) (hr : IsRootedOn L r w) :
    (∃ Q : Finset (Finset V), (∀ P ∈ Q, ∀ P' ∈ Q, Compatible P P') ∧
        (∀ P, 0 < x P → P ∈ Q) ∧ InConnectionSpace L Q w ∧ ExtensionEquation L Q x w) ↔
      ∀ a ∈ L, ∀ b ∈ L, splitDist x a b = splitDist w a b

/-- The tree weightings supported on the orthant `Q` that satisfy `ExtensionEquation` for the
target. When `Q` is in the connection space (`InConnectionSpace`), these are the points of the
source's extension space in that orthant. For other `Q` they need not extend the target: the
equations only concern splits of positive target weight, so a positive internal split can be added
to a four-leaf star. The pendant sums stay as they are, but the distances change.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3, Definition 3.9; numbering of arXiv:1807.04235v1)][grindstaff2019representations]. -/
def extensionSpaceOn (L : Finset V) (Q : Finset (Finset V)) (w : Finset V → ℝ) :
    Set (Finset V → ℝ) :=
  {x | IsTreeWeighting x ∧ (∀ P, 0 < x P → P ∈ Q) ∧ ExtensionEquation L Q x w}

/-- **The gluing identity of Result 4, the source's Proposition 3.10.** For two orthants of
the connection space, the extension space of their shared face is the intersection of either
one's extension space with the other orthant.

The connectivity and dimension clauses of Result 4 are not stated here. This identity needs
no hypothesis on `w` or on the orthants: it holds by unfolding the three extension spaces.

Source: [G. Grindstaff and M. Owen, *Representations of partial leaf sets in phylogenetic tree
space* (§3, Proposition 3.10, the identity for a shared face; numbering of
arXiv:1807.04235v1)][grindstaff2019representations]. -/
theorem_wanted extensionSpace_glues_on_shared_face
    (L : Finset V) (Q₁ Q₂ : Finset (Finset V)) (w : Finset V → ℝ) :
    extensionSpaceOn L (Q₁ ∩ Q₂) w
      = extensionSpaceOn L Q₁ w ∩ {x | ∀ P, 0 < x P → P ∈ Q₂}
      ∧ extensionSpaceOn L (Q₁ ∩ Q₂) w
      = {x | ∀ P, 0 < x P → P ∈ Q₁} ∩ extensionSpaceOn L Q₂ w

end WantedExt.Biology.BHVExtensionSpaceWanted
