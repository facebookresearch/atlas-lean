/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.Groves

/-!
# Testing groves and taking their unions

The tripartition test concerns a single family. In contrast, the grove union conjecture
compares three assertions about *all* finite databases. Its counterexamples below use
natural numbers as taxon labels. For 2-overlap groves the partition has a graph description.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§3.1–3.2, 3.4–3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

variable {α : Type*} [DecidableEq α]

/-- A finite family of taxon sets is a grove if and only if it passes the grove condition
for every split and every partition into three blocks. Each test asks for a compatible
assignment resolving some cross triple if there are any cross triples for that partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Theorem 3.7)][fischer2011groves] (not read; unverified). -/
public theorem_wanted isGrove_iff_isTripartitionGrove (S : Finset (Finset α)) :
    IsGrove S ↔ IsTripartitionGrove S

universe u

/-- The following assertions, each quantified over all taxon types, are equivalent: nonempty
maximal groves partition every finite database; groves sharing a taxon set have a grove as their
union; and distinct maximal groves in any one database are disjoint. Maximality tests the addition
of a single taxon set from the database.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Conjecture 1.1 and Lemma 3.8)][fischer2011groves] (not read; unverified). -/
public theorem_wanted groveUnionConjecture_equiv :
    let partition := ∀ (α : Type u) [DecidableEq α], MaximalGrovesPartition (IsGrove (α := α))
    let unionClosed := ∀ (α : Type u) [DecidableEq α], GroveUnionClosed (IsGrove (α := α))
    let disjoint := ∀ (α : Type u) [DecidableEq α], MaximalGrovesDisjoint (IsGrove (α := α))
    (partition ↔ unionClosed) ∧ (unionClosed ↔ disjoint)

/-- For natural-number taxa the nonempty maximal groves need not partition the database,
distinct maximal groves need not be disjoint, and union closure fails. In particular, adjoining
`{1}` separately to the one-member families on `{1,2,3}` and `{1,4,5}` gives two groves with
a common member whose union is not a grove.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Lemma 3.8 and Proposition 3.9, including its proof)][fischer2011groves] (not read; unverified). -/
public theorem_wanted groveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {1}}
    let B : Finset (Finset ℕ) := {{1, 4, 5}, {1}}
    IsGrove A ∧ IsGrove B ∧ (A ∩ B).Nonempty ∧ ¬ IsGrove (A ∪ B) ∧
      ¬ MaximalGrovesPartition (IsGrove (α := ℕ)) ∧ ¬ GroveUnionClosed (IsGrove (α := ℕ)) ∧
      ¬ MaximalGrovesDisjoint (IsGrove (α := ℕ))

/-- For natural-number taxa the families `{{1,2,3},{2,3,4},{4}}` and `{{4,5,6},{5,6,7},{4}}`
are informative groves sharing a member, but their union is not an informative grove.
Union closure fails for informative groves. The source does not prove the two further claims
that nonempty maximal informative groves need not partition the database and that distinct
maximal informative groves need not be disjoint.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Proposition 3.11 and its proof)][fischer2011groves] (not read; unverified). -/
public theorem_wanted informativeGroveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}, {4}}
    let B : Finset (Finset ℕ) := {{4, 5, 6}, {5, 6, 7}, {4}}
    IsInformativeGrove A ∧ IsInformativeGrove B ∧ (A ∩ B).Nonempty ∧
      ¬ IsInformativeGrove (A ∪ B) ∧
      ¬ MaximalGrovesPartition (IsInformativeGrove (α := ℕ)) ∧
      ¬ GroveUnionClosed (IsInformativeGrove (α := ℕ)) ∧
      ¬ MaximalGrovesDisjoint (IsInformativeGrove (α := ℕ))

/-- The families `{{1,2,3},{2,3,4}}` and `{{1,2,3},{1,3,4}}` are strictly informative groves
and share a taxon set. Their union is a grove but lacks an informative assignment for at least
one nontrivial partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Proposition 3.12 and its proof)][fischer2011groves] (not read; unverified). -/
public theorem_wanted strictlyInformativeGroveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}}
    let B : Finset (Finset ℕ) := {{1, 2, 3}, {1, 3, 4}}
    IsStrictlyInformativeGrove A ∧ IsStrictlyInformativeGrove B ∧ (A ∩ B).Nonempty ∧
      IsGrove (A ∪ B) ∧ ¬ IsStrictlyInformativeGrove (A ∪ B)

/-- Connectivity of the graph joining distinct taxon sets with at least two common taxa
suffices for the family to be a grove.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Theorem 3.16 and Corollary 3.17)][fischer2011groves] (not read; unverified). -/
public theorem_wanted isGrove_of_isTwoOverlapGrove {S : Finset (Finset α)}
    (hS : IsTwoOverlapGrove S) : IsGrove S

/-- If two 2-overlap groves have a taxon set in common, the 2-overlap graph of their union
is connected.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Theorem 3.18)][fischer2011groves] (not read; unverified). -/
public theorem_wanted IsTwoOverlapGrove.union {A B : Finset (Finset α)}
    (hA : IsTwoOverlapGrove A) (hB : IsTwoOverlapGrove B) (h : (A ∩ B).Nonempty) :
    IsTwoOverlapGrove (A ∪ B)

/-- Every finite database is partitioned by its maximal 2-overlap groves. The blocks are
exactly the vertex sets of its 2-overlap graph's connected components, including singleton
components. The empty database has the empty partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(§3.5, Theorem 3.18 and paragraph after its proof)][fischer2011groves] (not read; unverified). -/
public theorem_wanted maximalTwoOverlapGroves_partition (D : Finset (Finset α)) :
    ∃ π : Finpartition D,
      (∀ S, S ∈ π.parts ↔ IsMaximalGrove IsTwoOverlapGrove D S) ∧
      ∀ S : Finset (Finset α), S ∈ π.parts ↔
        ∃ C : (twoOverlapGraph D).ConnectedComponent, (S : Set (Finset α)) = Subtype.val '' C.supp

end Domains.Biology.Phylogenetics.Groves
