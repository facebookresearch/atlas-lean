/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Data.Finset.SymmDiffMedian
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Monotonic and non-contradictory consensus methods

A rooted phylogenetic tree on a finite set of taxa `α` is represented by its set of clusters, a
hierarchy on `α` (`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`). `Hierarchy α` is the
type of these trees, ordered by inclusion of cluster sets: `T ≤ T'` says that `T'` refines `T`.
A profile is a family `P : ι → Hierarchy α` (repetitions allowed), and a consensus method for
profiles indexed by `ι` is a map `(ι → Hierarchy α) → Hierarchy α`. A consensus method is
monotonic when it is `Monotone` for the pointwise order on profiles: refining every tree of a
profile refines the consensus tree.

## Main results

* `majorityRule_subset_strictMajority`: the clusters of majority rule with threshold $p > 50$ lie
  in the strict majority (`Finset.strictMajority`) of the trees' cluster sets.
* `monotone_strictConsensus`, `monotone_majorityRule`, `isNonContradictory_strictConsensus`,
  `isNonContradictory_majorityRule`: strict consensus and majority-rule consensus with threshold
  $50 < p \le 100$ are monotonic and non-contradictory; `isRegular_strictConsensus`,
  `isRegular_majorityRule`: they are also regular (unanimous, anonymous and neutral).
* `not_monotone_looseConsensus`, `looseConsensus_le_looseConsensus`: loose consensus is not
  monotonic on at least three taxa and two trees, but it is monotone when the refined profile is
  totally ordered by refinement.
* `strictConsensus_le`, `le_looseConsensus`: a monotonic, unanimous consensus method refines
  strict consensus, and loose consensus refines it on profiles whose clusters are compatible with
  all of their trees.
* `notMem_of_isCompatibleWith`, `notMem_and_notMem_of_isCompatibleWith`,
  `compatible_of_mem_looseConsensus`: clusters that the tree of a monotonic, unanimous consensus
  method cannot contain.
* `exists_crossing_subset`, `exists_le_not_isCompatibleWith`, `IsNonContradictory.isCoPareto`: a
  nonempty set of taxa compatible with a tree but not one of its clusters is contradicted by a
  refinement of the tree, and a monotonic, non-contradictory consensus method is co-Pareto.
* `monotone_nonContradictory_consensus`: one statement collecting the monotonicity and
  non-contradiction of strict and majority-rule consensus, the two loose-consensus results,
  `strictConsensus_le`, `le_looseConsensus`, the two corollaries for regular, monotonic methods and
  `IsNonContradictory.isCoPareto`.
* `infinite_isRegular_monotone_isNonContradictory`: on at least three taxa, infinitely many
  consensus methods defined for every profile size are regular, monotonic and non-contradictory
  and differ from strict and majority-rule consensus.

## Implementation notes

The properties of consensus methods are defined for profiles indexed by any type `ι`; the
consensus methods themselves take a nonempty finite index type. The source's profiles are tuples
of `k ≥ 1` trees on a taxon set `X`, that is `ι = Fin k`, and its consensus methods are defined for
every `X` and `k` at once; each result here is stated for one taxon set and one index type, except
`infinite_isRegular_monotone_isNonContradictory`, whose consensus methods are defined for every
profile size `Fin (k + 1)`. `IsUnanimous` and `IsAnonymous` are stated for maps on any type of
trees; the unrooted trees of `Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted` use them
too. Majority rule counts indices: a tree repeated in a profile counts with its multiplicity. The
source takes `p > 50` for majority rule; here also `p ≤ 100`: for `p > 100` no set of taxa, not
even the set of all taxa, is a cluster of `p%` of the trees.

The source gives no proof of the monotonicity of strict and majority-rule consensus, which it
credits to McMorris and Powers and to McMorris and Neumann; those proofs are derived here. The
counterexample for loose consensus is the source's on four taxa and two trees, carried out on any
`α` with at least three taxa and any `ι` with at least two indices.

## Not covered

The unrooted versions (§3.1.1, p. 7) of the source's results stated in this module are stated, as
separate theorems, in `Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted`, together with
the source's results on matrix representation with compatibility (MRC) in Theorems 3.5 and 3.8
(pp. 9–10). Adams and Aho consensus are treated in
`Domains.Biology.Phylogenetics.AdamsAhoConsensus`: Propositions 3.2 and 3.4 (pp. 7–8) are stated
there, and Proposition 3.3 (pp. 7–8) is stated for Adams and Aho consensus only for two profiles
that are each totally ordered by refinement; with only the refined profile ordered it fails
(`exists_not_le_adamsConsensus_of_chain`, `exists_not_le_ahoConsensus_of_chain`).

The source's results on matrix representation with parsimony (MRP) in Theorems 3.5 and 3.7
(pp. 9–10) are wanted statements in
`WantedExt.Biology.Phylogenetics.MatrixRepresentationParsimonyWanted`, with the notions of
`Domains.Biology.Phylogenetics.MatrixRepresentationParsimony`.

Not stated, for rooted or for unrooted trees:
* Proposition 3.6 (p. 10), on MRC and MRP when the refined profile is totally ordered;
* §3.2.1 (pp. 12–14), on MRP and MRC when taxa are added;
* Example 3.11 (p. 15) and Corollary 3.14 (p. 16).

## References

* [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of consensus
  methods and supertree methods*][fischer2025monotonicity]
-/

public section

namespace Domains.Biology.Phylogenetics.ConsensusMonotonicity

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy isHierarchy_completion)

section Trees

variable {α : Type*} [Fintype α]

/-- **Rooted phylogenetic trees, by their clusters.** For a finite set of taxa $\alpha$, a rooted
phylogenetic tree on $\alpha$ is represented by its set of clusters: a hierarchy on $\alpha$, that
is, a set of nonempty subsets of $\alpha$ that contains $\alpha$ and every singleton $\{x\}$, any
two of whose members $C$ and $D$ are nested or disjoint ($C \subseteq D$, $D \subseteq C$ or
$C \cap D = \emptyset$). Trees are ordered by inclusion of their sets of clusters: $T \le T'$ when
every cluster of $T$ is a cluster of $T'$, that is, when $T'$ refines $T$.

Source: introduced here, for the rooted phylogenetic $X$-trees of [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.1, pp. 3–4)][fischer2025monotonicity], which are defined there as rooted trees whose leaves
are labelled by $X$; the source notes that such a tree is determined by its clusters and orders
trees by inclusion of their sets of clusters. -/
abbrev Hierarchy (α : Type*) [Fintype α] : Type _ :=
  {H : Finset (Finset α) // IsHierarchy (univ : Finset α) H}

/-- **Compatibility of a set of taxa with a tree.** For a finite set of taxa $\alpha$, a set
$C \subseteq \alpha$ is compatible with a rooted phylogenetic tree $T$ on $\alpha$ (represented by
its set of clusters) when, for every cluster $D$ of $T$, the sets $C$ and $D$ are nested or
disjoint: $C \subseteq D$, $D \subseteq C$ or $C \cap D = \emptyset$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (§2.1, p. 4, and Definition 2.3, p. 5)
][fischer2025monotonicity]. -/
def IsCompatibleWith (C : Finset α) (T : Hierarchy α) : Prop :=
  ∀ D ∈ T.1, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

-- `IsCompatibleWith`, unfolded.
theorem isCompatibleWith_iff {C : Finset α} {T : Hierarchy α} :
    IsCompatibleWith C T ↔ ∀ D ∈ T.1, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D :=
  Iff.rfl

/-- **Clusters are compatible with their tree.** For a finite set of taxa $\alpha$ and a rooted
phylogenetic tree $T$ on $\alpha$ (represented by its set of clusters), every cluster of $T$ is
compatible with $T$.

Source: derived here. -/
theorem isCompatibleWith_of_mem {T : Hierarchy α} {C : Finset α} (hC : C ∈ T.1) :
    IsCompatibleWith C T :=
  fun D hD => T.2.2.2.2 C hC D hD

/-- **Relabelling the taxa of a tree.** For a finite set of taxa $\alpha$, a permutation $\pi$ of
$\alpha$ and a rooted phylogenetic tree $T$ on $\alpha$ (represented by its set of clusters),
$\pi(T)$ is the tree whose clusters are the images $\pi(C) = \{\pi(x) : x \in C\}$ of the clusters
$C$ of $T$.

Source: introduced here, for the trees $\pi(T)$ of [M. Fischer and M. Hendriksen, *A survey of the
monotonicity and non-contradiction of consensus methods and supertree methods* (proof of
Theorem 3.18, p. 18)][fischer2025monotonicity], where $\pi(T)$ is $T$ with its leaves permuted by
$\pi$. -/
def Hierarchy.relabel (π : Equiv.Perm α) (T : Hierarchy α) : Hierarchy α :=
  ⟨T.1.map π.finsetCongr.toEmbedding, by
    obtain ⟨hU, hsub, hsing, hlam⟩ := T.2
    refine ⟨mem_map.mpr ⟨univ, hU, by simp⟩, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨D, hD, rfl⟩ := mem_map.mp hC
      exact ⟨by simpa using (hsub D hD).1, subset_univ _⟩
    · intro x _
      exact mem_map.mpr ⟨{π.symm x}, hsing _ (mem_univ _), by simp⟩
    · intro C hC D hD
      obtain ⟨C', hC', rfl⟩ := mem_map.mp hC
      obtain ⟨D', hD', rfl⟩ := mem_map.mp hD
      simpa [map_subset_map, disjoint_map] using hlam C' hC' D' hD'⟩

-- The clusters of a relabelled tree.
theorem Hierarchy.mem_relabel {π : Equiv.Perm α} {T : Hierarchy α} {C : Finset α} :
    C ∈ (T.relabel π).1 ↔ C.map π.symm.toEmbedding ∈ T.1 := by
  simp [Hierarchy.relabel, mem_map_equiv, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply]

end Trees

/-! ### Properties of consensus methods -/

section Properties

variable {α : Type*} [Fintype α] {ι : Type*}

/-- **Unanimous consensus methods.** Let $\tau$ be a set of trees (for instance the rooted
phylogenetic trees on a finite set of taxa, each represented by its set of clusters) and let a set
$\iota$ index profiles $(T_i)_{i \in \iota}$ of trees in $\tau$. A consensus method $\phi$, a map
from such profiles to trees, is unanimous when every profile whose trees all equal one tree $T$ is
sent to $T$.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa, as one of the three properties of a regular method
that it credits to Bryant, Francis and Steel. -/
def IsUnanimous {τ : Type*} (φ : (ι → τ) → τ) : Prop :=
  ∀ T, φ (fun _ => T) = T

-- `IsUnanimous`, unfolded.
theorem isUnanimous_iff {τ : Type*} {φ : (ι → τ) → τ} :
    IsUnanimous φ ↔ ∀ T, φ (fun _ => T) = T :=
  Iff.rfl

/-- **Anonymous consensus methods.** Let $\tau$ be a set of trees (for instance the rooted
phylogenetic trees on a finite set of taxa, each represented by its set of clusters) and let a set
$\iota$ index profiles $(T_i)_{i \in \iota}$ of trees in $\tau$. A consensus method $\phi$, a map
from such profiles to trees, is anonymous when reordering a profile does not change its tree:
$\phi((T_{\sigma(i)})_{i}) = \phi((T_i)_i)$ for every bijection $\sigma$ of $\iota$.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa, as one of the three properties of a regular method
that it credits to Bryant, Francis and Steel. -/
def IsAnonymous {τ : Type*} (φ : (ι → τ) → τ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (P : ι → τ), φ (P ∘ σ) = φ P

-- `IsAnonymous`, unfolded.
theorem isAnonymous_iff {τ : Type*} {φ : (ι → τ) → τ} :
    IsAnonymous φ ↔ ∀ (σ : Equiv.Perm ι) (P : ι → τ), φ (P ∘ σ) = φ P :=
  Iff.rfl

/-- **Neutral consensus methods.** For a finite set of taxa $\alpha$, let a set $\iota$ index
profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its
set of clusters). A consensus method $\phi$, a map from such profiles to trees, is neutral when
relabelling the taxa of every tree of a profile by a permutation $\pi$ of $\alpha$ relabels its
tree in the same way: $\phi((\pi(T_i))_i) = \pi(\phi((T_i)_i))$, where $\pi(T)$ is the tree whose
clusters are the images under $\pi$ of the clusters of $T$.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa, as one of the three properties of a regular method
that it credits to Bryant, Francis and Steel. -/
def IsNeutral (φ : (ι → Hierarchy α) → Hierarchy α) : Prop :=
  ∀ (π : Equiv.Perm α) (P : ι → Hierarchy α), φ (fun i => (P i).relabel π) = (φ P).relabel π

-- `IsNeutral`, unfolded.
theorem isNeutral_iff {φ : (ι → Hierarchy α) → Hierarchy α} :
    IsNeutral φ ↔
      ∀ (π : Equiv.Perm α) (P : ι → Hierarchy α), φ (fun i => (P i).relabel π) = (φ P).relabel π :=
  Iff.rfl

/-- **Regular consensus methods.** For a finite set of taxa $\alpha$, let a set $\iota$ index
profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its
set of clusters). A consensus method $\phi$, a map from such profiles to trees, is regular when it
is unanimous (a profile of copies of one tree $T$ is sent to $T$), anonymous (reordering a profile
by a bijection of $\iota$ does not change its tree) and neutral (relabelling the taxa of every
tree of a profile by a permutation of $\alpha$ relabels its tree in the same way).

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa and credits it to Bryant, Francis and Steel. -/
def IsRegular (φ : (ι → Hierarchy α) → Hierarchy α) : Prop :=
  IsUnanimous φ ∧ IsAnonymous φ ∧ IsNeutral φ

-- `IsRegular`, unfolded.
theorem isRegular_iff {φ : (ι → Hierarchy α) → Hierarchy α} :
    IsRegular φ ↔ IsUnanimous φ ∧ IsAnonymous φ ∧ IsNeutral φ :=
  Iff.rfl

/-- **Co-Pareto consensus methods.** For a finite set of taxa $\alpha$, let a set $\iota$ index
profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its
set of clusters). A consensus method $\phi$, a map from such profiles to trees, is co-Pareto when
every cluster of $\phi((T_i)_i)$ is a cluster of at least one tree $T_i$ of the profile.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa. -/
def IsCoPareto (φ : (ι → Hierarchy α) → Hierarchy α) : Prop :=
  ∀ P C, C ∈ (φ P).1 → ∃ i, C ∈ (P i).1

-- `IsCoPareto`, unfolded.
theorem isCoPareto_iff {φ : (ι → Hierarchy α) → Hierarchy α} :
    IsCoPareto φ ↔ ∀ P C, C ∈ (φ P).1 → ∃ i, C ∈ (P i).1 :=
  Iff.rfl

/-- **Non-contradictory consensus methods.** For a finite set of taxa $\alpha$, let a set $\iota$
index profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by
its set of clusters). A consensus method $\phi$, a map from such profiles to trees, is
non-contradictory when every cluster $C$ of $\phi((T_i)_i)$ is compatible with at least one tree
$T_i$ of the profile: $C$ and each cluster $D$ of $T_i$ are nested or disjoint ($C \subseteq D$,
$D \subseteq C$ or $C \cap D = \emptyset$).

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(Definition 2.3, p. 5)][fischer2025monotonicity], which defines it for consensus methods on
profiles of any number $k \ge 1$ of trees on any set of taxa. -/
def IsNonContradictory (φ : (ι → Hierarchy α) → Hierarchy α) : Prop :=
  ∀ P C, C ∈ (φ P).1 → ∃ i, IsCompatibleWith C (P i)

-- `IsNonContradictory`, unfolded.
theorem isNonContradictory_iff {φ : (ι → Hierarchy α) → Hierarchy α} :
    IsNonContradictory φ ↔ ∀ P C, C ∈ (φ P).1 → ∃ i, IsCompatibleWith C (P i) :=
  Iff.rfl

/-- **Co-Pareto consensus methods are non-contradictory.** For a finite set of taxa $\alpha$ and
profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its
set of clusters) indexed by a set $\iota$, a consensus method $\phi$ such that every cluster of
$\phi((T_i)_i)$ is a cluster of some $T_i$ is non-contradictory: every cluster of $\phi((T_i)_i)$
is nested with or disjoint from each cluster of some $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.4, p. 8, and Theorem 3.8,
p. 10)][fischer2025monotonicity]. -/
theorem IsCoPareto.isNonContradictory {φ : (ι → Hierarchy α) → Hierarchy α}
    (h : IsCoPareto φ) : IsNonContradictory φ := by
  intro P C hC
  obtain ⟨i, hi⟩ := h P C hC
  exact ⟨i, isCompatibleWith_of_mem hi⟩

end Properties

/-! ### Adding a cluster to a tree -/

section Insert

variable {α : Type*} [Fintype α] [DecidableEq α]

-- The star tree, whose clusters are the set of all taxa and the singletons.
private def star (hU : (univ : Finset α).Nonempty) : Hierarchy α :=
  ⟨insert univ (∅ ∪ univ.image ({·})), isHierarchy_completion hU (by simp) (by simp)⟩

-- Every set of taxa is compatible with the star tree.
private theorem isCompatibleWith_star (hU : (univ : Finset α).Nonempty) (C : Finset α) :
    IsCompatibleWith C (star hU) := by
  intro D hD
  simp only [star, mem_insert, empty_union, mem_image, mem_univ, true_and] at hD
  rcases hD with rfl | ⟨x, rfl⟩
  · exact Or.inl (subset_univ C)
  · by_cases hx : x ∈ C
    · exact Or.inr (Or.inl (singleton_subset_iff.mpr hx))
    · exact Or.inr (Or.inr (disjoint_singleton_right.mpr hx))

-- Adding to a tree a nonempty set of taxa compatible with it gives a tree.
private def insertCluster (T : Hierarchy α) (C : Finset α) (hC : C.Nonempty)
    (hCT : IsCompatibleWith C T) : Hierarchy α :=
  ⟨insert C T.1, by
    obtain ⟨hU, hsub, hsing, hlam⟩ := T.2
    refine ⟨mem_insert_of_mem hU, ?_, fun x hx => mem_insert_of_mem (hsing x hx), ?_⟩
    · intro D hD
      rcases mem_insert.mp hD with hDC | hD'
      · exact ⟨hDC ▸ hC, subset_univ _⟩
      · exact hsub D hD'
    · intro D hD E hE
      rcases mem_insert.mp hD with hDC | hD' <;> rcases mem_insert.mp hE with hEC | hE'
      · exact Or.inl (by rw [hDC, hEC])
      · rw [hDC]
        exact hCT E hE'
      · rw [hEC]
        rcases hCT D hD' with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · exact hlam D hD' E hE'⟩

-- Every tree refines the star tree.
private theorem star_le (hU : (univ : Finset α).Nonempty) (T : Hierarchy α) : star hU ≤ T := by
  intro D hD
  simp only [star, mem_insert, empty_union, mem_image, mem_univ, true_and] at hD
  rcases hD with rfl | ⟨x, rfl⟩
  · exact T.2.1
  · exact T.2.2.2.1 x (mem_univ x)

end Insert

/-! ### Refinements and monotonic consensus methods -/

section Refinement

variable {α : Type*} [Fintype α] {ι : Type*}

/-- **A compatible set of taxa that is not a cluster is crossed inside every cluster around it.**
For a finite set of taxa $\alpha$, let $T$ be a rooted phylogenetic tree on $\alpha$ (represented by
its set of clusters), $C$ a nonempty set of taxa that is not a cluster of $T$ but is compatible
with $T$ (nested with or disjoint from each cluster of $T$), and $S$ a cluster of $T$ containing
$C$. Then some set of taxa $D \subseteq S$ is compatible with $T$ while $C$ and $D$ are neither
nested nor disjoint.

Source: derived here, for the refinement used in the proof of [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(Lemma 3.17, p. 17)][fischer2025monotonicity]. -/
theorem exists_crossing_subset (T : Hierarchy α) {C : Finset α} (hC : C.Nonempty)
    (hCT : C ∉ T.1) (hcomp : IsCompatibleWith C T) {S : Finset α} (hS : S ∈ T.1) (hCS : C ⊆ S) :
    ∃ D ⊆ S, IsCompatibleWith D T ∧ ¬ (C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) := by
  classical
  obtain ⟨-, -, hsing, hlam⟩ := T.2
  -- `A`: a smallest cluster of `T` containing `C` inside `S`.
  obtain ⟨A, hA, hAmin⟩ := exists_min_image (T.1.filter fun A => C ⊆ A ∧ A ⊆ S) card
    ⟨S, mem_filter.mpr ⟨hS, hCS, subset_rfl⟩⟩
  obtain ⟨hAT, hCA, hAS⟩ := mem_filter.mp hA
  -- `B`: a largest cluster of `T` containing `x` and contained in `C`.
  obtain ⟨x, hx⟩ := hC
  obtain ⟨B, hB, hBmax⟩ := exists_max_image (T.1.filter fun B => x ∈ B ∧ B ⊆ C) card
    ⟨{x}, mem_filter.mpr ⟨hsing x (mem_univ x), mem_singleton_self x,
      singleton_subset_iff.mpr hx⟩⟩
  obtain ⟨hBT, hxB, hBC⟩ := mem_filter.mp hB
  -- The new set `(A \ C) ∪ B` crosses `C`.
  have hDA : (A \ C) ∪ B ⊆ A := union_subset sdiff_subset (hBC.trans hCA)
  have hD : IsCompatibleWith ((A \ C) ∪ B) T := by
    intro E hE
    rcases hlam E hE A hAT with hEA | hAE | hEA
    · rcases hcomp E hE with hCE | hEC | hCE
      · -- `E` contains `C` and lies in `A`, so `E = A`.
        have hEq : E = A := eq_of_subset_of_card_le hEA
          (hAmin E (mem_filter.mpr ⟨hE, hCE, hEA.trans hAS⟩))
        exact Or.inl (hEq ▸ hDA)
      · rcases hlam E hE B hBT with hEB | hBE | hEB
        · exact Or.inr (Or.inl (hEB.trans subset_union_right))
        · -- `E` contains `B`, lies in `C` and contains `x`, so `E = B`.
          have hEq : B = E := eq_of_subset_of_card_le hBE
            (hBmax E (mem_filter.mpr ⟨hE, hBE hxB, hEC⟩))
          exact Or.inr (Or.inl (hEq ▸ subset_union_right))
        · refine Or.inr (Or.inr (disjoint_union_left.mpr ⟨?_, hEB.symm⟩))
          exact disjoint_of_subset_right hEC sdiff_disjoint
      · refine Or.inr (Or.inl fun y hy => mem_union_left _ (mem_sdiff.mpr ⟨hEA hy, ?_⟩))
        exact fun hyC => disjoint_left.mp hCE hyC hy
    · exact Or.inl (hDA.trans hAE)
    · exact Or.inr (Or.inr (disjoint_of_subset_left hDA hEA.symm))
  refine ⟨_, hDA.trans hAS, hD, fun h => ?_⟩
  rcases h with h | h | h
  · -- `C` is not `B`, so some taxon of `C` lies outside `(A \ C) ∪ B`.
    obtain ⟨z, hzC, hzB⟩ := not_subset.mp fun hCB : C ⊆ B => hCT (le_antisymm hCB hBC ▸ hBT)
    rcases mem_union.mp (h hzC) with hz | hz
    · exact (mem_sdiff.mp hz).2 hzC
    · exact hzB hz
  · -- `C` is not `A`, so some taxon of `A \ C` lies outside `C`.
    obtain ⟨y, hyA, hyC⟩ := not_subset.mp fun hAC : A ⊆ C => hCT (le_antisymm hCA hAC ▸ hAT)
    exact hyC (h (mem_union_left _ (mem_sdiff.mpr ⟨hyA, hyC⟩)))
  · exact disjoint_left.mp h hx (mem_union_right _ hxB)

/-- **A compatible set of taxa that is not a cluster is contradicted by a refinement.** For a
finite set of taxa $\alpha$, let $T$ be a rooted phylogenetic tree on $\alpha$ (represented by its
set of clusters) and $C$ a nonempty set of taxa that is not a cluster of $T$ but is compatible
with $T$ (nested with or disjoint from each cluster of $T$). Then some tree $T'$ refining $T$
(every cluster of $T$ is a cluster of $T'$) is not compatible with $C$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Lemma 3.17, p. 17)][fischer2025monotonicity], which
states it for a cluster $C$. -/
theorem exists_le_not_isCompatibleWith (T : Hierarchy α) {C : Finset α} (hC : C.Nonempty)
    (hCT : C ∉ T.1) (hcomp : IsCompatibleWith C T) :
    ∃ T' : Hierarchy α, T ≤ T' ∧ ¬ IsCompatibleWith C T' := by
  classical
  obtain ⟨D, -, hD, hCD⟩ := exists_crossing_subset T hC hCT hcomp T.2.1 (subset_univ C)
  have hDne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hCD (Or.inr (Or.inr (h ▸ disjoint_empty_right C)))
  exact ⟨insertCluster T D hDne hD, subset_insert _ _, fun h => hCD (h D (mem_insert_self _ _))⟩

/-- **Monotonic, non-contradictory consensus methods are co-Pareto.** For a finite set of taxa
$\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$
(each represented by its set of clusters), indexed by a set $\iota$, to trees. If $\phi$ is
monotonic ($T'_i$ refining $T_i$ for every $i$ implies that $\phi((T'_i)_i)$ refines
$\phi((T_i)_i)$, where $T'$ refines $T$ when every cluster of $T$ is a cluster of $T'$) and
non-contradictory (every cluster of $\phi((T_i)_i)$ is nested with or disjoint from each cluster
of some $T_i$), then it is co-Pareto: every cluster of $\phi((T_i)_i)$ is a cluster of at least
one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.16, p. 17)][fischer2025monotonicity]. -/
theorem IsNonContradictory.isCoPareto {φ : (ι → Hierarchy α) → Hierarchy α}
    (hmono : Monotone φ) (hnc : IsNonContradictory φ) : IsCoPareto φ := by
  classical
  intro P C hC
  by_contra hno'
  have hno : ∀ i, C ∉ (P i).1 := fun i hi => hno' ⟨i, hi⟩
  have hCne : C.Nonempty := ((φ P).2.2.1 C hC).1
  -- Refine every tree of the profile that is compatible with `C` to one that is not.
  have key : ∀ i, ∃ T', P i ≤ T' ∧ ¬ IsCompatibleWith C T' := by
    intro i
    by_cases h : IsCompatibleWith C (P i)
    · exact exists_le_not_isCompatibleWith (P i) hCne (hno i) h
    · exact ⟨P i, le_rfl, h⟩
  choose P' hle hnot using key
  obtain ⟨i, hi⟩ := hnc P' C (hmono hle hC)
  exact hnot i hi

/-- **A set crossing a compatible set is not a cluster of a monotonic, unanimous consensus
tree.** For a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$ (each represented by its set of clusters), indexed by a set
$\iota$, to trees, and let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$
implies that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every cluster of
$T$ is a cluster of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). If a
set of taxa $C_1$ is compatible with every $T_i$ (nested with or disjoint from each cluster of
$T_i$), and $C_1$ and a set $C_2$ are neither nested nor disjoint, then $C_2$ is not a cluster of
$\phi((T_i)_i)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.12, p. 15)][fischer2025monotonicity]. -/
theorem notMem_of_isCompatibleWith {φ : (ι → Hierarchy α) → Hierarchy α} (hmono : Monotone φ)
    (hu : IsUnanimous φ) (P : ι → Hierarchy α) {C₁ C₂ : Finset α}
    (h₁ : ∀ i, IsCompatibleWith C₁ (P i)) (h₁₂ : ¬ (C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ Disjoint C₁ C₂)) :
    C₂ ∉ (φ P).1 := by
  classical
  intro h₂
  have hne : C₁.Nonempty := nonempty_iff_ne_empty.mpr fun h => h₁₂ (Or.inl (h ▸ empty_subset _))
  have hU : (univ : Finset α).Nonempty := hne.mono (subset_univ C₁)
  -- Refine every tree of the profile by `C₁`, and compare with the tree whose only nontrivial
  -- cluster is `C₁`.
  let T := insertCluster (star hU) C₁ hne (isCompatibleWith_star hU C₁)
  let P' : ι → Hierarchy α := fun i => insertCluster (P i) C₁ hne (h₁ i)
  have hle : P ≤ P' := fun i => subset_insert _ _
  have hT : (fun _ => T) ≤ P' := by
    intro i D hD
    rcases mem_insert.mp hD with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (star_le hU (P i) h)
  have hC₁ : C₁ ∈ (φ P').1 := by
    have h := hmono hT
    rw [hu T] at h
    exact h (mem_insert_self _ _)
  exact h₁₂ ((φ P').2.2.2.2 C₁ hC₁ C₂ (hmono hle h₂))

/-- **Two crossing compatible sets are not clusters of a monotonic, unanimous consensus tree.**
For a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$ (each represented by its set of clusters), indexed by a set
$\iota$, to trees, and let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$
implies that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every cluster of
$T$ is a cluster of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). If two
sets of taxa $C_1$ and $C_2$ are each compatible with every $T_i$ (nested with or disjoint from each
cluster of $T_i$) but are neither nested nor disjoint, then neither is a cluster of
$\phi((T_i)_i)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Corollary 3.13, pp. 15–16)][fischer2025monotonicity],
which states it for regular consensus methods (unanimous, anonymous and neutral); the statement for
monotonic, unanimous methods is derived here. -/
theorem notMem_and_notMem_of_isCompatibleWith {φ : (ι → Hierarchy α) → Hierarchy α}
    (hmono : Monotone φ) (hu : IsUnanimous φ) (P : ι → Hierarchy α) {C₁ C₂ : Finset α}
    (h₁ : ∀ i, IsCompatibleWith C₁ (P i)) (h₂ : ∀ i, IsCompatibleWith C₂ (P i))
    (h₁₂ : ¬ (C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ Disjoint C₁ C₂)) :
    C₁ ∉ (φ P).1 ∧ C₂ ∉ (φ P).1 := by
  refine ⟨notMem_of_isCompatibleWith hmono hu P h₂ fun h => h₁₂ ?_,
    notMem_of_isCompatibleWith hmono hu P h₁ h₁₂⟩
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

end Refinement

/-! ### Strict, majority-rule and loose consensus -/

section Consensus

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Strict consensus.** For a finite set of taxa $\alpha$ and a profile $(T_i)_{i \in \iota}$ of
rooted phylogenetic trees on $\alpha$ (each represented by its set of clusters), indexed by a
nonempty finite set $\iota$ (repetitions allowed), the strict consensus tree is the tree whose
clusters are the sets of taxa that are clusters of every $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Definition 2.4, p. 5)][fischer2025monotonicity]. -/
def strictConsensus (P : ι → Hierarchy α) : Hierarchy α :=
  ⟨univ.filter fun C => ∀ i, C ∈ (P i).1, by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun i => (P i).2.1⟩, fun C hC => ?_,
      fun x hx => mem_filter.mpr ⟨mem_univ _, fun i => (P i).2.2.2.1 x hx⟩,
      fun C hC D hD => ?_⟩
    · exact (P i₀).2.2.1 C ((mem_filter.mp hC).2 i₀)
    · exact (P i₀).2.2.2.2 C ((mem_filter.mp hC).2 i₀) D ((mem_filter.mp hD).2 i₀)⟩

-- The clusters of `strictConsensus`.
theorem mem_strictConsensus {P : ι → Hierarchy α} {C : Finset α} :
    C ∈ (strictConsensus P).1 ↔ ∀ i, C ∈ (P i).1 := by
  simp [strictConsensus]

-- A profile in which a set of taxa is a cluster of at least `p%` of the trees, with `p > 50`,
-- has it as a cluster of more than half of the trees.
private theorem card_lt_two_mul {p : ℝ} (hp : 50 < p) {c : ℕ}
    (h : p * Fintype.card ι ≤ 100 * c) : Fintype.card ι < 2 * c := by
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h50 : (50 : ℝ) * Fintype.card ι < p * Fintype.card ι := mul_lt_mul_of_pos_right hp hk
  have : (Fintype.card ι : ℝ) < 2 * c := by linarith
  exact_mod_cast this

/-- **Majority-rule consensus.** For a finite set of taxa $\alpha$, a real number $p$ with
$50 < p \le 100$, and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$
(each represented by its set of clusters), indexed by a nonempty finite set $\iota$ with $k$
elements (repetitions allowed), the majority-rule consensus tree $\mathrm{MR}_p$ is the tree whose
clusters are the sets of taxa that are clusters of at least $p\%$ of the trees: of $T_i$ for at
least $pk/100$ of the indices $i$. The bound $p \le 100$ is needed: for $p > 100$ not even the
set of all taxa is a cluster of $p\%$ of the trees.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Definition 2.4, p. 5)][fischer2025monotonicity], which
defines it for $p > 50$. -/
noncomputable def majorityRule (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100) (P : ι → Hierarchy α) :
    Hierarchy α :=
  ⟨univ.filter fun C => p * Fintype.card ι ≤ 100 * (univ.filter fun i => C ∈ (P i).1).card, by
    classical
    -- With `p ≤ 100`, a cluster of every tree passes the threshold.
    have hall : ∀ C : Finset α, (∀ i, C ∈ (P i).1) →
        p * Fintype.card ι ≤ 100 * (univ.filter fun i => C ∈ (P i).1).card := by
      intro C hC
      rw [filter_true_of_mem fun i _ => hC i, card_univ]
      exact mul_le_mul_of_nonneg_right hp100 (Nat.cast_nonneg _)
    have hsome : ∀ C : Finset α,
        p * Fintype.card ι ≤ 100 * (univ.filter fun i => C ∈ (P i).1).card → ∃ i, C ∈ (P i).1 := by
      intro C hC
      have := card_lt_two_mul hp hC
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i => C ∈ (P i).1).card)
      exact ⟨i, (mem_filter.mp hi).2⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _, hall _ fun i => (P i).2.1⟩, fun C hC => ?_,
      fun x hx => mem_filter.mpr ⟨mem_univ _, hall _ fun i => (P i).2.2.2.1 x hx⟩,
      fun C hC D hD => ?_⟩
    · obtain ⟨i, hi⟩ := hsome C (mem_filter.mp hC).2
      exact (P i).2.2.1 C hi
    · have hC' := card_lt_two_mul hp (mem_filter.mp hC).2
      have hD' := card_lt_two_mul hp (mem_filter.mp hD).2
      obtain ⟨i, hi⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
        (by rw [card_univ]; omega :
          #(univ : Finset ι) < #(univ.filter fun i => C ∈ (P i).1) +
            #(univ.filter fun i => D ∈ (P i).1))
      rw [mem_inter, mem_filter, mem_filter] at hi
      exact (P i).2.2.2.2 C hi.1.2 D hi.2.2⟩

-- The clusters of `majorityRule`.
theorem mem_majorityRule {p : ℝ} {hp : 50 < p} {hp100 : p ≤ 100} {P : ι → Hierarchy α}
    {C : Finset α} :
    C ∈ (majorityRule p hp hp100 P).1 ↔
      p * Fintype.card ι ≤ 100 * (univ.filter fun i => C ∈ (P i).1).card := by
  simp [majorityRule]

/-- **Majority-rule clusters lie in the strict majority.** For a finite set of taxa $\alpha$, a
real number $p$ with $50 < p \le 100$ and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic
trees on $\alpha$ (each represented by its set of clusters) indexed by a nonempty finite set
$\iota$, every cluster of the majority-rule consensus tree $\mathrm{MR}_p$ (a cluster of $T_i$
for at least $p\%$ of the indices $i$) is a cluster of $T_i$ for more than half of the indices
$i$.

Source: derived here, for the majority-rule consensus of [M. Fischer and M. Hendriksen, *A survey
of the monotonicity and non-contradiction of consensus methods and supertree methods*
(Definition 2.4, p. 5)][fischer2025monotonicity]. -/
theorem majorityRule_subset_strictMajority (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100)
    (P : ι → Hierarchy α) : (majorityRule p hp hp100 P).1 ⊆ strictMajority fun i => (P i).1 :=
  fun C hC => mem_filter.mpr ⟨mem_univ C, card_lt_two_mul hp (mem_majorityRule.mp hC)⟩

/-- **Loose consensus.** For a finite set of taxa $\alpha$ and a profile $(T_i)_{i \in \iota}$ of
rooted phylogenetic trees on $\alpha$ (each represented by its set of clusters), indexed by a
nonempty finite set $\iota$ (repetitions allowed), the loose (or semi-strict) consensus tree is the
tree whose clusters are the clusters of at least one $T_i$ that are compatible with every tree
$T_j$ of the profile, that is, nested with or disjoint from each cluster of every $T_j$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Definition 2.4, p. 5)][fischer2025monotonicity]. -/
def looseConsensus (P : ι → Hierarchy α) : Hierarchy α :=
  ⟨univ.filter fun C => (∃ i, C ∈ (P i).1) ∧ ∀ j, ∀ D ∈ (P j).1, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D, by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨mem_filter.mpr ⟨mem_univ _, ⟨i₀, (P i₀).2.1⟩,
      fun j D _ => Or.inr (Or.inl (subset_univ D))⟩, fun C hC => ?_, fun x hx => ?_,
      fun C hC D hD => ?_⟩
    · obtain ⟨i, hi⟩ := (mem_filter.mp hC).2.1
      exact (P i).2.2.1 C hi
    · refine mem_filter.mpr ⟨mem_univ _, ⟨i₀, (P i₀).2.2.2.1 x hx⟩, fun j D _ => ?_⟩
      by_cases hxD : x ∈ D
      · exact Or.inl (singleton_subset_iff.mpr hxD)
      · exact Or.inr (Or.inr (disjoint_singleton_left.mpr hxD))
    · obtain ⟨j, hj⟩ := (mem_filter.mp hD).2.1
      exact (mem_filter.mp hC).2.2 j D hj⟩

-- The clusters of `looseConsensus`.
theorem mem_looseConsensus {P : ι → Hierarchy α} {C : Finset α} :
    C ∈ (looseConsensus P).1 ↔ (∃ i, C ∈ (P i).1) ∧ ∀ j, IsCompatibleWith C (P j) := by
  simp [looseConsensus, IsCompatibleWith]

/-! ### Strict and majority-rule consensus are monotonic and non-contradictory -/

/-- **Strict consensus is monotonic.** For a finite set of taxa $\alpha$ and profiles
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, if $T'_i$ refines $T_i$ for every $i$ (every
cluster of $T_i$ is a cluster of $T'_i$), then the strict consensus tree of $(T'_i)_i$ refines that
of $(T_i)_i$; the strict consensus tree has as clusters the clusters of every tree of the profile.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.1, p. 7)][fischer2025monotonicity], which
credits it to McMorris and Powers and to McMorris and Neumann. -/
theorem monotone_strictConsensus :
    Monotone (strictConsensus : (ι → Hierarchy α) → Hierarchy α) := by
  intro P P' h C hC
  rw [mem_strictConsensus] at hC ⊢
  exact fun i => h i (hC i)

/-- **Majority-rule consensus is monotonic.** For a finite set of taxa $\alpha$, a real number $p$
with $50 < p \le 100$ and profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$
(each represented by its set of clusters) indexed by a nonempty finite set $\iota$, if $T'_i$
refines $T_i$ for every $i$ (every cluster of $T_i$ is a cluster of $T'_i$), then the majority-rule
consensus tree $\mathrm{MR}_p$ of $(T'_i)_i$ refines that of $(T_i)_i$; $\mathrm{MR}_p$ has as
clusters the sets of taxa that are clusters of at least $p\%$ of the trees of the profile, counted
with repetition.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.1, p. 7)][fischer2025monotonicity], which
credits it to McMorris and Powers and to McMorris and Neumann, and defines $\mathrm{MR}_p$ for
$p > 50$. -/
theorem monotone_majorityRule (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100) :
    Monotone (majorityRule (α := α) (ι := ι) p hp hp100) := by
  intro P P' h C hC
  rw [mem_majorityRule] at hC ⊢
  have hcard : (univ.filter fun i => C ∈ (P i).1).card ≤
      (univ.filter fun i => C ∈ (P' i).1).card :=
    card_le_card (monotone_filter_right _ fun i _ hi => h i hi)
  calc p * Fintype.card ι ≤ 100 * (univ.filter fun i => C ∈ (P i).1).card := hC
    _ ≤ 100 * (univ.filter fun i => C ∈ (P' i).1).card := by
      gcongr

/-- **Strict consensus is co-Pareto.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, every cluster of the strict consensus tree
(whose clusters are the clusters of every $T_i$) is a cluster of at least one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.4, p. 8)][fischer2025monotonicity].
-/
theorem isCoPareto_strictConsensus :
    IsCoPareto (strictConsensus : (ι → Hierarchy α) → Hierarchy α) := by
  intro P C hC
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨i₀, mem_strictConsensus.mp hC i₀⟩

/-- **Majority-rule consensus is co-Pareto.** For a finite set of taxa $\alpha$, a real number $p$
with $50 < p \le 100$ and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$
(each represented by its set of clusters) indexed by a nonempty finite set $\iota$, every cluster
of the majority-rule consensus tree $\mathrm{MR}_p$ (whose clusters are the sets of taxa that are
clusters of at least $p\%$ of the trees, counted with repetition) is a cluster of at least one
$T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.4, p. 8)][fischer2025monotonicity],
which defines $\mathrm{MR}_p$ for $p > 50$. -/
theorem isCoPareto_majorityRule (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100) :
    IsCoPareto (majorityRule (α := α) (ι := ι) p hp hp100) := by
  intro P C hC
  have := card_lt_two_mul hp (mem_majorityRule.mp hC)
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i => C ∈ (P i).1).card)
  exact ⟨i, (mem_filter.mp hi).2⟩

/-- **Loose consensus is co-Pareto.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, every cluster of the loose consensus tree
(whose clusters are the clusters of some $T_i$ compatible with every tree of the profile) is a
cluster of at least one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.4, p. 8)][fischer2025monotonicity].
-/
theorem isCoPareto_looseConsensus :
    IsCoPareto (looseConsensus : (ι → Hierarchy α) → Hierarchy α) :=
  fun _ _ hC => (mem_looseConsensus.mp hC).1

/-- **Strict consensus is non-contradictory.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, every cluster of the strict consensus tree
(whose clusters are the clusters of every $T_i$) is compatible with at least one $T_i$: nested with
or disjoint from each cluster of $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.4, p. 8)][fischer2025monotonicity]. -/
theorem isNonContradictory_strictConsensus :
    IsNonContradictory (strictConsensus : (ι → Hierarchy α) → Hierarchy α) :=
  isCoPareto_strictConsensus.isNonContradictory

/-- **Majority-rule consensus is non-contradictory.** For a finite set of taxa $\alpha$, a real
number $p$ with $50 < p \le 100$ and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on
$\alpha$ (each represented by its set of clusters) indexed by a nonempty finite set $\iota$, every
cluster of the majority-rule consensus tree $\mathrm{MR}_p$ (whose clusters are the sets of taxa
that are clusters of at least $p\%$ of the trees, counted with repetition) is compatible with at
least one $T_i$: nested with or disjoint from each cluster of $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.4, p. 8)][fischer2025monotonicity], which
defines $\mathrm{MR}_p$ for $p > 50$. -/
theorem isNonContradictory_majorityRule (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100) :
    IsNonContradictory (majorityRule (α := α) (ι := ι) p hp hp100) :=
  (isCoPareto_majorityRule p hp hp100).isNonContradictory

/-- **Strict consensus is regular.** For a finite set of taxa $\alpha$ and profiles
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, strict consensus (whose clusters are the
clusters of every $T_i$) is unanimous (a profile of copies of one tree $T$ is sent to $T$),
anonymous (reordering a profile by a bijection of $\iota$ does not change its tree) and neutral
(relabelling the taxa of every tree of a profile by a permutation of $\alpha$ relabels its tree in
the same way).

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Remark, p. 5, and §3.3.1, p. 16)
][fischer2025monotonicity], which credits the regularity of strict and majority-rule consensus to
Bryant, Francis and Steel. -/
theorem isRegular_strictConsensus :
    IsRegular (strictConsensus : (ι → Hierarchy α) → Hierarchy α) := by
  refine ⟨fun T => Subtype.ext ?_, fun σ P => Subtype.ext ?_, fun π P => Subtype.ext ?_⟩ <;>
    ext C
  · simp only [mem_strictConsensus, forall_const]
  · simp only [mem_strictConsensus, Function.comp_apply]
    exact (σ.surjective.forall (p := fun i => C ∈ (P i).1)).symm
  · simp only [mem_strictConsensus, Hierarchy.mem_relabel]

/-- **Majority-rule consensus is regular.** For a finite set of taxa $\alpha$, a real number $p$
with $50 < p \le 100$ and profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$
(each represented by its set of clusters) indexed by a nonempty finite set $\iota$, majority-rule
consensus $\mathrm{MR}_p$ (whose clusters are the sets of taxa that are clusters of at least $p\%$
of the trees, counted with repetition) is unanimous (a profile of copies of one tree $T$ is sent to
$T$), anonymous (reordering a profile by a bijection of $\iota$ does not change its tree) and
neutral (relabelling the taxa of every tree of a profile by a permutation of $\alpha$ relabels its
tree in the same way).

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Remark, p. 5, and §3.3.1, p. 16)
][fischer2025monotonicity], which credits the regularity of strict and majority-rule consensus to
Bryant, Francis and Steel, and defines $\mathrm{MR}_p$ for $p > 50$. -/
theorem isRegular_majorityRule (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100) :
    IsRegular (majorityRule (α := α) (ι := ι) p hp hp100) := by
  refine ⟨fun T => Subtype.ext ?_, fun σ P => Subtype.ext ?_, fun π P => Subtype.ext ?_⟩ <;>
    ext C
  · rw [mem_majorityRule]
    by_cases hC : C ∈ T.1
    · rw [filter_true_of_mem fun _ _ => hC, card_univ]
      exact iff_of_true (mul_le_mul_of_nonneg_right hp100 (Nat.cast_nonneg _)) hC
    · rw [filter_false_of_mem fun _ _ => hC, card_empty, Nat.cast_zero, mul_zero]
      have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
      exact iff_of_false (not_le.mpr (mul_pos (by linarith) hk)) hC
  · have hcard : (univ.filter fun i => C ∈ ((P ∘ σ) i).1).card =
        (univ.filter fun i => C ∈ (P i).1).card := card_equiv σ fun i => by simp
    rw [mem_majorityRule, mem_majorityRule, hcard]
  · simp only [mem_majorityRule, Hierarchy.mem_relabel]

/-! ### Loose consensus -/

/-- **Loose consensus is not monotonic.** For a finite set of taxa $\alpha$ with at least three
elements and a finite set $\iota$ with at least two elements, there are profiles
$(T_i)_{i \in \iota}$ and $(T'_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each
represented by its set of clusters) such that $T'_i$ refines $T_i$ for every $i$ (every cluster of
$T_i$ is a cluster of $T'_i$) but the loose consensus tree of $(T'_i)_i$ does not refine that of
$(T_i)_i$; the loose consensus tree has as clusters the clusters of some tree of the profile that
are nested with or disjoint from each cluster of every tree of the profile.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.2, p. 7)][fischer2025monotonicity], whose
counterexample has four taxa and two trees; the statement for any $\alpha$ with at least three
elements and any $\iota$ with at least two elements is derived here. -/
theorem not_monotone_looseConsensus (hα : 3 ≤ Fintype.card α) (hι : 2 ≤ Fintype.card ι) :
    ¬ Monotone (looseConsensus : (ι → Hierarchy α) → Hierarchy α) := by
  classical
  intro hmono
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hα
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.mp hι
  have hU : (univ : Finset α).Nonempty := ⟨a, mem_univ a⟩
  let T₁ := insertCluster (star hU) {a, b} (insert_nonempty _ _) (isCompatibleWith_star hU _)
  let T₂ := insertCluster (star hU) {b, c} (insert_nonempty _ _) (isCompatibleWith_star hU _)
  let P : ι → Hierarchy α := fun i => if i = i₀ then T₁ else star hU
  let P' : ι → Hierarchy α := fun i => if i = i₀ then T₁ else T₂
  have hle : P ≤ P' := by
    intro i
    by_cases h : i = i₀
    · simp only [P, P', h, ↓reduceIte]
      exact le_rfl
    · simp only [P, P', h, ↓reduceIte]
      exact subset_insert _ _
  have hmem : {a, b} ∈ (looseConsensus P).1 := by
    refine mem_looseConsensus.mpr ⟨⟨i₀, ?_⟩, fun j => ?_⟩
    · simp only [P, ↓reduceIte]
      exact mem_insert_self _ _
    · by_cases h : j = i₀
      · simp only [P, h, ↓reduceIte]
        exact isCompatibleWith_of_mem (mem_insert_self _ _)
      · simp only [P, h, ↓reduceIte]
        exact isCompatibleWith_star hU _
  have hnot : {a, b} ∉ (looseConsensus P').1 := by
    intro hmem'
    have hbcP : {b, c} ∈ (P' i₁).1 := by
      simp only [P', Ne.symm hi, ↓reduceIte]
      exact mem_insert_self _ _
    rcases (mem_looseConsensus.mp hmem').2 i₁ _ hbcP with h | h | h
    · have ha : a ∈ ({b, c} : Finset α) := h (mem_insert_self a {b})
      simp only [mem_insert, mem_singleton] at ha
      exact ha.elim hab hac
    · have hc : c ∈ ({a, b} : Finset α) := h (mem_insert_of_mem (mem_singleton_self c))
      simp only [mem_insert, mem_singleton] at hc
      exact hc.elim (fun h => hac h.symm) (fun h => hbc h.symm)
    · exact disjoint_left.mp h (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_self b {c})
  exact hnot (hmono hle hmem)

/-- **Loose consensus is monotone on totally ordered refinements.** For a finite set of taxa
$\alpha$ and profiles $(T_i)_{i \in \iota}$ and $(T'_i)_{i \in \iota}$ of rooted phylogenetic trees
on $\alpha$ (each represented by its set of clusters) indexed by a nonempty finite set $\iota$, if
$T'_i$ refines $T_i$ for every $i$ (every cluster of $T_i$ is a cluster of $T'_i$) and any two
trees $T'_i$, $T'_j$ are comparable (one refines the other), then the loose consensus tree of
$(T'_i)_i$ refines that of $(T_i)_i$; the loose consensus tree has as clusters the clusters of some
tree of the profile that are nested with or disjoint from each cluster of every tree of the
profile.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.3, pp. 7–8)][fischer2025monotonicity]. -/
theorem looseConsensus_le_looseConsensus {P P' : ι → Hierarchy α} (h : P ≤ P')
    (hlin : ∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) : looseConsensus P ≤ looseConsensus P' := by
  -- A most refined tree of `P'`.
  obtain ⟨m, -, hm⟩ := exists_max_image (univ : Finset ι) (fun i => (P' i).1.card) univ_nonempty
  have hmax : ∀ i, P' i ≤ P' m := by
    intro i
    rcases hlin i m with him | hmi
    · exact him
    · exact (Subtype.ext (eq_of_subset_of_card_le hmi (hm i (mem_univ i)))).ge
  intro C hC
  obtain ⟨⟨i, hi⟩, -⟩ := mem_looseConsensus.mp hC
  have hCm : C ∈ (P' m).1 := hmax i (h i hi)
  exact mem_looseConsensus.mpr ⟨⟨m, hCm⟩, fun j D hD => (P' m).2.2.2.2 C hCm D (hmax j hD)⟩

/-! ### Monotonic, unanimous consensus methods -/

/-- **Monotonic, unanimous consensus methods refine strict consensus.** For a finite set of taxa
$\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$
(each represented by its set of clusters), indexed by a nonempty finite set $\iota$, to trees. If
$\phi$ is monotonic ($T'_i$ refining $T_i$ for every $i$ implies that $\phi((T'_i)_i)$ refines
$\phi((T_i)_i)$, where $T'$ refines $T$ when every cluster of $T$ is a cluster of $T'$) and
unanimous (a profile of copies of one tree $T$ is sent to $T$), then $\phi((T_i)_i)$ refines the
strict consensus tree of $(T_i)_i$, whose clusters are the clusters of every $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.9, p. 14)][fischer2025monotonicity]. -/
theorem strictConsensus_le {φ : (ι → Hierarchy α) → Hierarchy α} (hmono : Monotone φ)
    (hu : IsUnanimous φ) (P : ι → Hierarchy α) : strictConsensus P ≤ φ P := by
  have hle : (fun _ => strictConsensus P) ≤ P := fun i _ hC => mem_strictConsensus.mp hC i
  calc strictConsensus P = φ fun _ => strictConsensus P := (hu _).symm
    _ ≤ φ P := hmono hle

/-- **Loose consensus refines monotonic, unanimous consensus methods on compatible profiles.**
For a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$ (each represented by its set of clusters), indexed by a nonempty
finite set $\iota$, to trees. Let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$ implies
that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every cluster of $T$ is
a cluster of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). If every
cluster of every $T_i$ is compatible with every $T_j$ (nested with or disjoint from each cluster of
$T_j$), then the loose consensus tree of $(T_i)_i$, whose clusters are the clusters of some $T_i$
compatible with every $T_j$, refines $\phi((T_i)_i)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.10, p. 15)][fischer2025monotonicity]. -/
theorem le_looseConsensus {φ : (ι → Hierarchy α) → Hierarchy α} (hmono : Monotone φ)
    (hu : IsUnanimous φ) (P : ι → Hierarchy α)
    (hP : ∀ i j, ∀ C ∈ (P i).1, IsCompatibleWith C (P j)) : φ P ≤ looseConsensus P := by
  have hle : P ≤ fun _ => looseConsensus P :=
    fun i C hC => mem_looseConsensus.mpr ⟨⟨i, hC⟩, fun j => hP i j C hC⟩
  calc φ P ≤ φ fun _ => looseConsensus P := hmono hle
    _ = looseConsensus P := hu _

/-- **Clusters of a monotonic, unanimous consensus tree are compatible with loose consensus.** For
a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of rooted phylogenetic
trees on $\alpha$ (each represented by its set of clusters), indexed by a nonempty finite set
$\iota$, to trees, and let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$ implies that
$\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every cluster of $T$ is a
cluster of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). Then every
cluster $C$ of $\phi((T_i)_i)$ and every cluster $D$ of the loose consensus tree of $(T_i)_i$
(whose clusters are the clusters of some $T_i$ nested with or disjoint from each cluster of every
$T_j$) are nested or disjoint: $C \subseteq D$, $D \subseteq C$ or $C \cap D = \emptyset$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Corollary 3.15, p. 16)][fischer2025monotonicity], which
states it for regular consensus methods (unanimous, anonymous and neutral); the statement for
monotonic, unanimous methods is derived here. -/
theorem compatible_of_mem_looseConsensus {φ : (ι → Hierarchy α) → Hierarchy α}
    (hmono : Monotone φ) (hu : IsUnanimous φ) (P : ι → Hierarchy α) {C D : Finset α}
    (hC : C ∈ (φ P).1) (hD : D ∈ (looseConsensus P).1) : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  by_contra h
  refine notMem_of_isCompatibleWith hmono hu P (mem_looseConsensus.mp hD).2 (fun h' => h ?_) hC
  rcases h' with h' | h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inl h'
  · exact Or.inr (Or.inr h'.symm)

end Consensus

/-! ### Infinitely many regular, monotonic, non-contradictory consensus methods -/

section Infinite

variable {α : Type*} [Fintype α] [DecidableEq α]

-- A profile of `s` trees whose first `r` trees are `T₁` and whose others are `T₀`.
private def splitProfile {s : ℕ} (r : ℕ) (T₁ T₀ : Hierarchy α) : Fin s → Hierarchy α :=
  fun i => if (i : ℕ) < r then T₁ else T₀

private theorem card_splitProfile {s r : ℕ} (hr : r ≤ s) {T₁ T₀ : Hierarchy α} {C : Finset α}
    (h₁ : C ∈ T₁.1) (h₀ : C ∉ T₀.1) :
    (univ.filter fun i : Fin s => C ∈ (splitProfile r T₁ T₀ i).1).card = r := by
  have hfilt : (univ.filter fun i : Fin s => C ∈ (splitProfile r T₁ T₀ i).1) =
      univ.filter fun i : Fin s => (i : ℕ) < r :=
    filter_congr fun i _ => by
      by_cases hi : (i : ℕ) < r
      · simp only [splitProfile, hi, ↓reduceIte, h₁]
      · simp only [splitProfile, hi, ↓reduceIte, h₀]
  rw [hfilt, Fin.card_filter_val_lt, min_eq_right hr]

/-- **Infinitely many regular, monotonic, non-contradictory consensus methods.** Let $\alpha$ be a
finite set of at least three taxa. Consider consensus methods $\Phi$ defined for profiles of every
size: for each $k \ge 1$, $\Phi_k$ maps profiles $(T_1, \dots, T_k)$ of rooted phylogenetic trees
on $\alpha$ (each represented by its set of clusters) to trees. There are infinitely many such
$\Phi$ for which every $\Phi_k$ is regular (unanimous, anonymous and neutral), monotonic (refining
every tree of a profile refines the consensus tree) and non-contradictory (every cluster of the
consensus tree is nested with or disjoint from each cluster of some tree of the profile), and
which differ from strict consensus (whose clusters are the clusters of every tree) and from
majority-rule consensus $\mathrm{MR}_p$ (whose clusters are the clusters of at least $p\%$ of the
trees) for every real number $p$ with $50 < p \le 100$. The bound on $\alpha$ is needed: on fewer
than three taxa there is at most one rooted tree.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.18, p. 17)][fischer2025monotonicity], which
states it for consensus methods defined for every set of taxa and every profile size; the
statement for one set of taxa, with methods defined for every profile size, is derived here. -/
theorem infinite_isRegular_monotone_isNonContradictory (hα : 3 ≤ Fintype.card α) :
    {Φ : ∀ k : ℕ, (Fin (k + 1) → Hierarchy α) → Hierarchy α |
      (∀ k, IsRegular (Φ k) ∧ Monotone (Φ k) ∧ IsNonContradictory (Φ k)) ∧
        Φ ≠ (fun _ => strictConsensus) ∧
        ∀ (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100),
          Φ ≠ fun _ => majorityRule p hp hp100}.Infinite := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hα
  have hU : (univ : Finset α).Nonempty := ⟨a, mem_univ a⟩
  let T₁ := insertCluster (star hU) {a, b} (insert_nonempty _ _) (isCompatibleWith_star hU _)
  let T₀ := star hU
  have h₁ : ({a, b} : Finset α) ∈ T₁.1 := mem_insert_self _ _
  have h₀ : ({a, b} : Finset α) ∉ T₀.1 := by
    simp only [T₀, star, mem_insert, empty_union, mem_image, mem_univ, true_and, not_or,
      not_exists]
    refine ⟨fun h => ?_, fun x h => ?_⟩
    · have hc : c ∈ ({a, b} : Finset α) := h ▸ mem_univ c
      simp only [mem_insert, mem_singleton] at hc
      exact hc.elim (fun h => hac h.symm) (fun h => hbc h.symm)
    · have ha : a ∈ ({x} : Finset α) := h ▸ mem_insert_self a {b}
      have hb : b ∈ ({x} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self b)
      exact hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
  let thr (m k : ℕ) : ℕ := if k = 2 * m + 2 then m + 2 else k + 1
  have hthr1 (m k : ℕ) : Fintype.card (Fin (k + 1)) < 2 * thr m k := by
    simp only [thr, Fintype.card_fin]
    split_ifs with h <;> omega
  have hthr2 (m k : ℕ) : thr m k ≤ Fintype.card (Fin (k + 1)) := by
    simp only [thr, Fintype.card_fin]
    split_ifs with h <;> omega
  -- The threshold `thr m k` out of `k + 1` trees, as a percentage.
  let pct (m k : ℕ) : ℝ := 100 * (thr m k : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hpos (k : ℕ) : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpct1 (m k : ℕ) : 50 < pct m k := by
    have h : ((k + 1 : ℕ) : ℝ) < 2 * (thr m k : ℝ) := by
      have := hthr1 m k
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [lt_div_iff₀ (hpos k)]
    linarith
  have hpct2 (m k : ℕ) : pct m k ≤ 100 := by
    have h : (thr m k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have := hthr2 m k
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [div_le_iff₀ (hpos k)]
    linarith
  let Φ (m : ℕ) : ∀ k : ℕ, (Fin (k + 1) → Hierarchy α) → Hierarchy α :=
    fun k => majorityRule (pct m k) (hpct1 m k) (hpct2 m k)
  have key (m k r : ℕ) (hr : r ≤ k + 1) :
      ({a, b} : Finset α) ∈ (Φ m k (splitProfile r T₁ T₀)).1 ↔ thr m k ≤ r := by
    change ({a, b} : Finset α) ∈ (majorityRule (pct m k) _ _ (splitProfile r T₁ T₀)).1 ↔ _
    rw [mem_majorityRule, card_splitProfile hr h₁ h₀, Fintype.card_fin]
    change 100 * (thr m k : ℝ) / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 100 * (r : ℝ) ↔ _
    rw [div_mul_cancel₀ _ (hpos k).ne']
    constructor
    · intro h
      have : (thr m k : ℝ) ≤ r := by linarith
      exact_mod_cast this
    · intro h
      have : (thr m k : ℝ) ≤ r := by exact_mod_cast h
      linarith
  have hthr_eq (m : ℕ) : thr m (2 * m + 2) = m + 2 := by simp [thr]
  refine Set.infinite_of_injective_forall_mem (f := Φ) (fun m m' hmm' => ?_) (fun m => ?_)
  · have h := (key m (2 * m + 2) (m + 2) (by omega)).mpr (hthr_eq m).le
    rw [hmm', key m' (2 * m + 2) (m + 2) (by omega)] at h
    simp only [thr] at h
    split_ifs at h with h' <;> omega
  · refine ⟨fun k => ⟨isRegular_majorityRule _ _ _, monotone_majorityRule _ _ _,
      isNonContradictory_majorityRule _ _ _⟩, fun hΦ => ?_, fun p hp hp100 hΦ => ?_⟩
    · have h := (key m (2 * m + 2) (m + 2) (by omega)).mpr (hthr_eq m).le
      rw [congrFun hΦ (2 * m + 2), mem_strictConsensus] at h
      have h' := h ⟨m + 2, by omega⟩
      simp only [splitProfile, lt_irrefl, ↓reduceIte] at h'
      exact h₀ h'
    · have h1 := (key m (2 * m + 2) (m + 2) (by omega)).mpr (hthr_eq m).le
      rw [congrFun hΦ (2 * m + 2), mem_majorityRule, card_splitProfile (by omega) h₁ h₀,
        Fintype.card_fin] at h1
      have h2 : ({a, b} : Finset α) ∉ (Φ m (4 * m + 5) (splitProfile (4 * m + 5) T₁ T₀)).1 := by
        rw [key m (4 * m + 5) (4 * m + 5) (by omega)]
        simp only [thr]
        split_ifs with h' <;> omega
      rw [congrFun hΦ (4 * m + 5), mem_majorityRule, card_splitProfile (by omega) h₁ h₀,
        Fintype.card_fin] at h2
      push_cast at h1 h2
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith

end Infinite

/-! ### The results together -/

section Main

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Monotonic and non-contradictory consensus methods.** Let $\alpha$ be a finite set of taxa
and $\iota$ a nonempty finite set indexing profiles $\mathcal P = (T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$, each tree represented by its set of clusters (repetitions
allowed). A consensus method $\phi$ maps each profile to a tree. Write $T \le T'$ when the tree
$T'$ refines the tree $T$ (every cluster of $T$ is a cluster of $T'$); $\phi$ is monotonic when,
for profiles $\mathcal P = (T_i)_i$ and $\mathcal P' = (T'_i)_i$, $T_i \le T'_i$ for every $i$
implies $\phi(\mathcal P) \le \phi(\mathcal P')$. A set of taxa is compatible with a tree when it
is nested with or disjoint from each of its clusters. Then:

- strict consensus (whose clusters are the clusters of every $T_i$) and, for every real number $p$
  with $50 < p \le 100$, majority-rule consensus $\mathrm{MR}_p$ (whose clusters are the sets of
  taxa that are clusters of $T_i$ for at least $p\%$ of the indices $i$) are monotonic and
  non-contradictory: every cluster of the consensus tree is compatible with at least one tree of
  the profile;
- if $\alpha$ has at least three elements and $\iota$ at least two, loose consensus (whose
  clusters are the clusters of some $T_i$ compatible with every $T_j$) is not monotonic; still,
  the loose consensus tree of $\mathcal P'$ refines that of $\mathcal P$ whenever $T_i \le T'_i$
  for every $i$ and any two trees of $\mathcal P'$ are comparable;
- if $\phi$ is monotonic and unanimous (it sends a profile of copies of one tree to that tree),
  then $\mathrm{strict}(\mathcal P) \le \phi(\mathcal P)$ for the strict consensus tree of every
  profile $\mathcal P$, and $\phi(\mathcal P) \le \mathrm{loose}(\mathcal P)$ for the loose
  consensus tree of every profile $\mathcal P$ each cluster of whose trees is compatible with all
  of its trees;
- if $\phi$ is regular (unanimous; anonymous: reordering a profile does not change its tree; and
  neutral: relabelling the taxa of every tree of a profile by a permutation of $\alpha$ relabels its
  tree in the same way) and monotonic, then every cluster of $\phi(\mathcal P)$ and every cluster
  of the loose consensus tree of $\mathcal P$ are nested or disjoint, and two sets of taxa that are
  compatible with every tree of $\mathcal P$ but are neither nested nor disjoint are both not
  clusters of $\phi(\mathcal P)$;
- every monotonic, non-contradictory consensus method is co-Pareto: every cluster of
  $\phi(\mathcal P)$ is a cluster of at least one $T_i$.

This theorem does not state the source's versions of these results for unrooted trees and splits
(§3.1.1, p. 7), its results on Adams and Aho consensus (Propositions 3.2–3.4, pp. 7–8), on MRP and
MRC (§3.2, pp. 9–14), or its Theorem 3.18 (p. 17).

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.1, p. 7; Propositions 3.2–3.4, pp. 7–8;
Theorems 3.9 and 3.10, pp. 14–15; Corollaries 3.13 and 3.15, pp. 15–16; Theorem 3.16, p. 17)
][fischer2025monotonicity], which credits the monotonicity of strict and majority-rule consensus
to McMorris and Powers and to McMorris and Neumann, defines $\mathrm{MR}_p$ for $p > 50$, and gives
a counterexample for loose consensus with four taxa and two trees; the statement of that
counterexample for any $\alpha$ with at least three elements and any $\iota$ with at least two is
derived here. -/
theorem monotone_nonContradictory_consensus :
    (Monotone (strictConsensus : (ι → Hierarchy α) → Hierarchy α) ∧
        IsNonContradictory (strictConsensus : (ι → Hierarchy α) → Hierarchy α)) ∧
      (∀ (p : ℝ) (hp : 50 < p) (hp100 : p ≤ 100),
        Monotone (majorityRule (α := α) (ι := ι) p hp hp100) ∧
          IsNonContradictory (majorityRule (α := α) (ι := ι) p hp hp100)) ∧
      (3 ≤ Fintype.card α → 2 ≤ Fintype.card ι →
        ¬ Monotone (looseConsensus : (ι → Hierarchy α) → Hierarchy α)) ∧
      (∀ P P' : ι → Hierarchy α, P ≤ P' → (∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) →
        looseConsensus P ≤ looseConsensus P') ∧
      (∀ φ : (ι → Hierarchy α) → Hierarchy α, Monotone φ → IsUnanimous φ →
        ∀ P, strictConsensus P ≤ φ P) ∧
      (∀ φ : (ι → Hierarchy α) → Hierarchy α, Monotone φ → IsUnanimous φ →
        ∀ P : ι → Hierarchy α, (∀ i j, ∀ C ∈ (P i).1, IsCompatibleWith C (P j)) →
          φ P ≤ looseConsensus P) ∧
      (∀ φ : (ι → Hierarchy α) → Hierarchy α, IsRegular φ → Monotone φ →
        ∀ P : ι → Hierarchy α, ∀ C ∈ (φ P).1, ∀ D ∈ (looseConsensus P).1,
          C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) ∧
      (∀ φ : (ι → Hierarchy α) → Hierarchy α, IsRegular φ → Monotone φ →
        ∀ (P : ι → Hierarchy α) (C₁ C₂ : Finset α), (∀ i, IsCompatibleWith C₁ (P i)) →
          (∀ i, IsCompatibleWith C₂ (P i)) → ¬ (C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ Disjoint C₁ C₂) →
            C₁ ∉ (φ P).1 ∧ C₂ ∉ (φ P).1) ∧
      (∀ φ : (ι → Hierarchy α) → Hierarchy α, Monotone φ → IsNonContradictory φ →
        IsCoPareto φ) :=
  ⟨⟨monotone_strictConsensus, isNonContradictory_strictConsensus⟩,
    fun p hp hp100 =>
      ⟨monotone_majorityRule p hp hp100, isNonContradictory_majorityRule p hp hp100⟩,
    not_monotone_looseConsensus,
    fun _ _ h hlin => looseConsensus_le_looseConsensus h hlin,
    fun _ hmono hu P => strictConsensus_le hmono hu P,
    fun _ hmono hu P hP => le_looseConsensus hmono hu P hP,
    fun _ hreg hmono P _ hC _ hD => compatible_of_mem_looseConsensus hmono hreg.1 P hC hD,
    fun _ hreg hmono P _ _ h₁ h₂ h₁₂ =>
      notMem_and_notMem_of_isCompatibleWith hmono hreg.1 P h₁ h₂ h₁₂,
    fun _ hmono hnc => hnc.isCoPareto hmono⟩

end Main

end Domains.Biology.Phylogenetics.ConsensusMonotonicity
