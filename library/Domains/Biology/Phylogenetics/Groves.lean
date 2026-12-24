/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition

/-!
# Phylogenetic groves

The objects being partitioned are taxon sets, not taxa. A block contributes the union of its
members' taxa. Trees are rooted binary hierarchies: restricting a tree intersects its clusters
with the requested leaf set, dropping empty intersections and identifying repeated clusters.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§2–3)][fischer2011groves] (not read; unverified).
-/

public section

namespace Domains.Biology.Phylogenetics.Groves

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

variable {α : Type*} [DecidableEq α] {S : Finset (Finset α)}

/-- A supertree for the cluster systems `P` is a rooted binary tree on the union of the taxon
sets in `S` whose restriction to each member `X` is exactly `P X`. A singleton gives a one-leaf
tree; an empty input set, if allowed, contributes no clusters.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(§2, p. 3)][fischer2011groves] (not read; unverified). -/
def IsSupertree (P : S → Finset (Finset α)) (H : Finset (Finset α)) : Prop :=
  IsBinaryHierarchy (S.biUnion id) H ∧ ∀ X : S, (H.image (· ∩ X.val)).erase ∅ = P X

/-- The cluster systems induced on the members of `S` by a common rooted binary supertree.
Each nonempty member carries a binary hierarchy, and an empty member has no clusters.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(§2, p. 3)][fischer2011groves] (not read; unverified). -/
structure TopologyAssignment (S : Finset (Finset α)) where
  /-- The induced cluster system on each member: a binary hierarchy on a nonempty member
  and no clusters on an empty member. -/
  trees : S → Finset (Finset α)
  /-- Compatibility rules out resolving triples by an empty collection of supertrees. -/
  compatible : ∃ H, IsSupertree trees H

/-- Three distinct taxa from the family, not all present in the union of any one block of `π`.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 2.1)][fischer2011groves] (not read; unverified). -/
def IsCrossTriple (π : Finpartition S) (T : Finset α) : Prop :=
  T.card = 3 ∧ T ⊆ S.biUnion id ∧ ∀ B ∈ π.parts, ¬ T ⊆ B.biUnion id

/-- The assignment forces one fixed rooted triplet on some cross triple of `π`: the pair
`x,y` and the outgroup `z` are chosen before quantifying over all its supertrees.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definitions 2.2–2.3)][fischer2011groves] (not read; unverified). -/
def IsInformativeFor (π : Finpartition S) (P : TopologyAssignment S) : Prop :=
  ∃ t : Triplet α, IsCrossTriple π {t.x, t.y, t.z} ∧
    ∀ H, IsSupertree P.trees H → DisplaysTriplet H t

/-- If there is a cross triple, some compatible assignment must resolve at least one cross
triple, not necessarily the one witnessing existence.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 2.4)][fischer2011groves] (not read; unverified). -/
def GroveCondition (π : Finpartition S) : Prop :=
  (∃ T, IsCrossTriple π T) → ∃ P, IsInformativeFor π P

/-- A grove satisfies the grove condition for every partition. The assignment may vary with
the partition. Partitions with fewer than two blocks have no cross triples.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 2.4)][fischer2011groves] (not read; unverified). -/
def IsGrove (S : Finset (Finset α)) : Prop :=
  ∀ π : Finpartition S, GroveCondition π

/-- A tripartition grove passes the grove test on every partition into two or three blocks.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 3.6)][fischer2011groves] (not read; unverified). -/
def IsTripartitionGrove (S : Finset (Finset α)) : Prop :=
  ∀ π : Finpartition S, π.parts.card = 2 ∨ π.parts.card = 3 → GroveCondition π

/-- An informative grove is a grove admitting an informative assignment for some partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 3.10(1))][fischer2011groves] (not read; unverified). -/
def IsInformativeGrove (S : Finset (Finset α)) : Prop :=
  IsGrove S ∧ ∃ π : Finpartition S, ∃ P, IsInformativeFor π P

/-- A strictly informative grove admits an informative assignment for every partition with
at least two blocks, including those for which the ordinary grove condition requires none.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 3.10(2) and proof of Proposition 3.12)][fischer2011groves] (not read; unverified). -/
def IsStrictlyInformativeGrove (S : Finset (Finset α)) : Prop :=
  IsGrove S ∧ ∀ π : Finpartition S, 2 ≤ π.parts.card → ∃ P, IsInformativeFor π P

/-- The simple graph on `S` in which distinct taxon sets are adjacent if their intersection
contains at least two taxa.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 3.14)][fischer2011groves] (not read; unverified). -/
def twoOverlapGraph (S : Finset (Finset α)) : SimpleGraph S :=
  SimpleGraph.fromRel fun X Y : S => 2 ≤ (X.val ∩ Y.val).card

/-- A 2-overlap grove has a connected 2-overlap graph. Connectivity includes nonemptiness.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 3.15)][fischer2011groves] (not read; unverified). -/
def IsTwoOverlapGrove (S : Finset (Finset α)) : Prop :=
  (twoOverlapGraph S).Connected

variable (G : Finset (Finset α) → Prop)

/-- A maximal grove of kind `G` in a database `D` is a subfamily of that kind to which no
single further member of `D` can be added while retaining `G`. The empty family is a maximal
ordinary grove in the empty database.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Definition 2.5)][fischer2011groves] (not read; unverified). -/
def IsMaximalGrove (D S : Finset (Finset α)) : Prop :=
  S ⊆ D ∧ G S ∧ ∀ X ∈ D, X ∉ S → ¬ G (insert X S)

/-- In every database the nonempty maximal groves of kind `G` are precisely the blocks of a
partition. The empty family is not a block, even when it is maximal.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Conjecture 1.1(1))][fischer2011groves] (not read; unverified). -/
def MaximalGrovesPartition : Prop :=
  ∀ D : Finset (Finset α), ∃ π : Finpartition D,
    ∀ S, S ∈ π.parts ↔ S.Nonempty ∧ IsMaximalGrove G D S

/-- Groves of kind `G` sharing a member (an entire taxon set) have union of the same kind.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Conjecture 1.1(2))][fischer2011groves] (not read; unverified). -/
def GroveUnionClosed : Prop :=
  ∀ A B, G A → G B → (A ∩ B).Nonempty → G (A ∪ B)

/-- In each database distinct maximal groves of kind `G` share no taxon set.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Conjecture 1.1(3))][fischer2011groves] (not read; unverified). -/
def MaximalGrovesDisjoint : Prop :=
  ∀ D A B, IsMaximalGrove G D A → IsMaximalGrove G D B → A ≠ B → Disjoint A B

/-! ## Defining lemmas -/

lemma isSupertree_iff {P : S → Finset (Finset α)} {H : Finset (Finset α)} :
    IsSupertree P H ↔ IsBinaryHierarchy (S.biUnion id) H ∧
      ∀ X : S, (H.image (· ∩ X.val)).erase ∅ = P X := Iff.rfl

lemma isCrossTriple_iff {π : Finpartition S} {T : Finset α} :
    IsCrossTriple π T ↔ T.card = 3 ∧ T ⊆ S.biUnion id ∧ ∀ B ∈ π.parts, ¬ T ⊆ B.biUnion id :=
  Iff.rfl

lemma isInformativeFor_iff {π : Finpartition S} {P : TopologyAssignment S} :
    IsInformativeFor π P ↔ ∃ t : Triplet α, IsCrossTriple π {t.x, t.y, t.z} ∧
      ∀ H, IsSupertree P.trees H → DisplaysTriplet H t := Iff.rfl

lemma groveCondition_iff {π : Finpartition S} :
    GroveCondition π ↔ ((∃ T, IsCrossTriple π T) → ∃ P, IsInformativeFor π P) := Iff.rfl

lemma isGrove_iff : IsGrove S ↔ ∀ π : Finpartition S, GroveCondition π := Iff.rfl

lemma isTripartitionGrove_iff :
    IsTripartitionGrove S ↔ ∀ π : Finpartition S,
      π.parts.card = 2 ∨ π.parts.card = 3 → GroveCondition π := Iff.rfl

lemma isInformativeGrove_iff :
    IsInformativeGrove S ↔ IsGrove S ∧ ∃ π : Finpartition S, ∃ P, IsInformativeFor π P := Iff.rfl

lemma isStrictlyInformativeGrove_iff :
    IsStrictlyInformativeGrove S ↔ IsGrove S ∧
      ∀ π : Finpartition S, 2 ≤ π.parts.card → ∃ P, IsInformativeFor π P := Iff.rfl

lemma twoOverlapGraph_adj {X Y : S} :
    (twoOverlapGraph S).Adj X Y ↔ X ≠ Y ∧ 2 ≤ (X.val ∩ Y.val).card := by
  rw [twoOverlapGraph, SimpleGraph.fromRel_adj, Finset.inter_comm Y.val, or_self]

lemma isTwoOverlapGrove_iff : IsTwoOverlapGrove S ↔ (twoOverlapGraph S).Connected := Iff.rfl

variable {G}

lemma isMaximalGrove_iff {D : Finset (Finset α)} :
    IsMaximalGrove G D S ↔ S ⊆ D ∧ G S ∧ ∀ X ∈ D, X ∉ S → ¬ G (insert X S) := Iff.rfl

lemma maximalGrovesPartition_iff :
    MaximalGrovesPartition G ↔ ∀ D : Finset (Finset α), ∃ π : Finpartition D,
      ∀ S, S ∈ π.parts ↔ S.Nonempty ∧ IsMaximalGrove G D S := Iff.rfl

lemma groveUnionClosed_iff :
    GroveUnionClosed G ↔ ∀ A B, G A → G B → (A ∩ B).Nonempty → G (A ∪ B) := Iff.rfl

lemma maximalGrovesDisjoint_iff :
    MaximalGrovesDisjoint G ↔ ∀ D A B,
      IsMaximalGrove G D A → IsMaximalGrove G D B → A ≠ B → Disjoint A B := Iff.rfl

end Domains.Biology.Phylogenetics.Groves
