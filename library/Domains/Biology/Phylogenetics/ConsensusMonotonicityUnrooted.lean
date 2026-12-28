/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ConsensusMonotonicity
public import Domains.Biology.Phylogenetics.FairProportionShapley
public import Domains.Biology.Phylogenetics.MajorityRulePlusSupertree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Monotonic and non-contradictory consensus methods for unrooted trees

An unrooted phylogenetic tree on a finite set of taxa `α` is represented by its nontrivial
splits: a split `A | Aᶜ` is stored by both of its sides, both sides have at least two taxa, and
any two stored splits are compatible (`Cslib.Bioinformatics.Phylogenetics.Splits.Compatible`).
The unordered pairs `s(A, Aᶜ)` of a tree form a split system in the sense of
`Domains.Biology.Phylogenetics.FairProportionShapley.IsSplitSystem`, whose induced cluster system
is the set of stored sides (`isSplitSystem_image`, `splitClusters_image`).
`UnrootedTree α` is the type of these trees, ordered by inclusion of split sets: `T ≤ T'` says
that `T'` refines `T`. Trivial splits, which every tree has, are left implicit. The sides of the
splits not containing a fixed taxon `a` form a tree on `univ` anchored at `a` in the sense of
`Phylogenetics.MajorityRulePlus.IsTreeOn` (`isTreeOn_filter_notMem`). Trees are not represented
through `IsTreeOn` itself: it fixes an anchor taxon, which relabelling the taxa (neutrality) moves.

Profiles, consensus methods and their properties are as in
`Domains.Biology.Phylogenetics.ConsensusMonotonicity`, with splits in place of clusters.

## Main results

* `monotone_strictConsensus`, `monotone_majorityRule`, `isCoPareto_consensus`,
  `isNonContradictory_consensus`, `isRegular_consensus`: strict and majority-rule consensus of
  unrooted trees are monotonic, co-Pareto, non-contradictory and (for $50 < p \le 100$) regular,
  and loose consensus is co-Pareto and non-contradictory.
* `not_monotone_looseConsensus` (at least four taxa and two trees),
  `looseConsensus_le_looseConsensus`: loose consensus is not monotonic, but it is monotone when
  the refined profile is totally ordered by refinement.
* `strictConsensus_le`, `le_looseConsensus`, `notMem_of_isCompatibleWith`,
  `notMem_and_notMem_of_isCompatibleWith`, `compatible_of_mem_looseConsensus`: the results on
  monotonic, unanimous consensus methods.
* `exists_le_not_isCompatibleWith`, `IsNonContradictory.isCoPareto`: a nontrivial split
  compatible with a tree but not one of its splits is contradicted by a refinement, and a
  monotonic, non-contradictory consensus method is co-Pareto.
* `infinite_isRegular_monotone_isNonContradictory`: on at least four taxa, infinitely many
  consensus methods defined for every profile size are regular, monotonic and non-contradictory
  and differ from strict and majority-rule consensus.
* `IsMRCTree`, `IsMRCTree.exists_mem`, `IsMRCTree.exists_isCompatibleWith`, `not_monotone_mrc`:
  matrix representation with compatibility (MRC) is co-Pareto and non-contradictory, and two
  profiles of three trees on four taxa, each with exactly one MRC tree, show that it is not
  monotonic.

## References

* [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of consensus
  methods and supertree methods*][fischer2025monotonicity]
-/

public section

namespace Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits
  (Compatible Compatible.symm compatible_compl_left compatible_compl_right
    compatible_iff_nested_or_disjoint isHierarchy_completion)
open Domains.Biology.Phylogenetics.ConsensusMonotonicity
  (Hierarchy exists_crossing_subset IsUnanimous IsAnonymous isUnanimous_iff isAnonymous_iff)

/-! ### Unrooted trees as split systems -/

section Trees

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **The nontrivial splits of an unrooted phylogenetic tree.** For a finite set of taxa
$\alpha$, a family $S$ of subsets of $\alpha$ is the set of nontrivial splits of an unrooted
phylogenetic tree on $\alpha$, each split $A \mid \alpha \setminus A$ stored by both of its
sides, when $S$ contains the complement $\alpha \setminus A$ of each of its members $A$, every
member and its complement have at least two elements, and any two members $A, B$ are compatible:
one of $A \cap B$, $A \setminus B$, $B \setminus A$, $\alpha \setminus (A \cup B)$ is empty.

Source: introduced here, for the unrooted phylogenetic $X$-trees and their sets of nontrivial
splits $\Sigma^*(T)$ of [M. Fischer and M. Hendriksen, *A survey of the monotonicity and
non-contradiction of consensus methods and supertree methods* (§2.1, p. 3)
][fischer2025monotonicity], which recalls that a set of pairwise compatible splits determines a
unique tree. -/
def IsTreeSplits (S : Finset (Finset α)) : Prop :=
  (∀ A ∈ S, Aᶜ ∈ S) ∧ (∀ A ∈ S, 2 ≤ A.card ∧ 2 ≤ Aᶜ.card) ∧ ∀ A ∈ S, ∀ B ∈ S, Compatible A B

-- `IsTreeSplits`, unfolded.
theorem isTreeSplits_iff {S : Finset (Finset α)} :
    IsTreeSplits S ↔
      (∀ A ∈ S, Aᶜ ∈ S) ∧ (∀ A ∈ S, 2 ≤ A.card ∧ 2 ≤ Aᶜ.card) ∧ ∀ A ∈ S, ∀ B ∈ S, Compatible A B :=
  Iff.rfl

/-- **Unrooted phylogenetic trees, by their splits.** For a finite set of taxa $\alpha$, an
unrooted phylogenetic tree on $\alpha$ is represented by its set of nontrivial splits, each split
$A \mid \alpha \setminus A$ stored by both of its sides: a family of subsets of $\alpha$ closed
under complement, whose members and their complements have at least two elements, and any two of
whose members are compatible. Trees are ordered by inclusion of their split sets: $T \le T'$ when
every split of $T$ is a split of $T'$, that is, when $T'$ refines $T$.

Source: introduced here, for the unrooted phylogenetic $X$-trees of [M. Fischer and M.
Hendriksen, *A survey of the monotonicity and non-contradiction of consensus methods and supertree
methods* (§2.1, pp. 3–4)][fischer2025monotonicity], which orders them by inclusion of their split
sets. -/
abbrev UnrootedTree (α : Type) [Fintype α] [DecidableEq α] : Type :=
  {S : Finset (Finset α) // IsTreeSplits S}

/-- **Compatibility of a split with an unrooted tree.** For a finite set of taxa $\alpha$, the
split with side $A \subseteq \alpha$ is compatible with an unrooted phylogenetic tree $T$ on
$\alpha$ (represented by its nontrivial splits) when it is compatible with every split
$B \mid \alpha \setminus B$ of $T$: one of $A \cap B$, $A \setminus B$, $B \setminus A$,
$\alpha \setminus (A \cup B)$ is empty.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (§2.1, p. 3, and Definition 2.3, p. 5)
][fischer2025monotonicity]. -/
def IsCompatibleWith (A : Finset α) (T : UnrootedTree α) : Prop :=
  ∀ B ∈ T.1, Compatible A B

-- `IsCompatibleWith`, unfolded.
theorem isCompatibleWith_iff {A : Finset α} {T : UnrootedTree α} :
    IsCompatibleWith A T ↔ ∀ B ∈ T.1, Compatible A B :=
  Iff.rfl

/-- **Splits are compatible with their tree.** For a finite set of taxa $\alpha$ and an unrooted
phylogenetic tree $T$ on $\alpha$ (represented by its nontrivial splits), every split of $T$ is
compatible with $T$.

Source: derived here. -/
theorem isCompatibleWith_of_mem {T : UnrootedTree α} {A : Finset α} (hA : A ∈ T.1) :
    IsCompatibleWith A T :=
  fun B hB => T.2.2.2 A hA B hB

/-- **Rooting an unrooted tree at a taxon.** For a finite set of taxa $\alpha$, an unrooted
phylogenetic tree $T$ on $\alpha$ (represented by its nontrivial splits, both sides stored) and a
taxon $a$, the sides of the splits of $T$ not containing $a$ form a tree on $\alpha$ anchored at
$a$: each has at least two taxa, misses at least two taxa, and any two are compatible.

Source: derived here. -/
theorem isTreeOn_filter_notMem (T : UnrootedTree α) (a : α) :
    Phylogenetics.MajorityRulePlus.IsTreeOn univ a (T.1.filter (a ∉ ·)) := by
  refine ⟨mem_univ a, fun C hC => ?_, fun C hC D hD =>
    T.2.2.2 C (mem_filter.mp hC).1 D (mem_filter.mp hD).1⟩
  obtain ⟨hCT, haC⟩ := mem_filter.mp hC
  refine ⟨subset_univ C, haC, (T.2.2.1 C hCT).1, ?_⟩
  rw [← compl_eq_univ_sdiff]
  exact (T.2.2.1 C hCT).2

/-- **Unrooted trees give split systems.** For a finite set of taxa $\alpha$ and an unrooted
phylogenetic tree $T$ on $\alpha$ (represented by its nontrivial splits, both sides stored), the
unordered pairs $\{A, \alpha \setminus A\}$ for the sides $A$ of the splits of $T$ form a split
system: each of them is a bipartition of $\alpha$ into two nonempty parts.

Source: derived here. -/
theorem isSplitSystem_image (T : UnrootedTree α) :
    FairProportionShapley.IsSplitSystem (T.1.image fun A => s(A, Aᶜ)) := by
  intro S hS
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
  have h := T.2.2.1 A hA
  exact ⟨A, card_pos.mp (by omega), card_pos.mp (by omega), rfl⟩

/-- **The sides of the split system of an unrooted tree.** For a finite set of taxa $\alpha$ and an
unrooted phylogenetic tree $T$ on $\alpha$ (represented by its nontrivial splits, both sides
stored), the sets $C \subseteq \alpha$ such that $\{C, \alpha \setminus C\}$ is one of the unordered
pairs $\{A, \alpha \setminus A\}$ for the sides $A$ of the splits of $T$ are exactly those sides.

Source: derived here. -/
theorem splitClusters_image (T : UnrootedTree α) :
    FairProportionShapley.splitClusters (T.1.image fun A => s(A, Aᶜ)) = T.1 := by
  ext C
  simp only [FairProportionShapley.splitClusters, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨A, hA, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, h2⟩
    · exact hA
    · exact h2 ▸ T.2.1 A hA
  · intro hC
    exact ⟨C, hC, rfl⟩

-- A trivial split (a side with at most one taxon) is compatible with every split.
private theorem compatible_of_card_le_one {A B : Finset α} (h : A.card ≤ 1 ∨ Aᶜ.card ≤ 1) :
    Compatible A B := by
  have key : ∀ A' : Finset α, A'.card ≤ 1 → Compatible A' B := by
    intro A' hA'
    by_cases hsub : A' ⊆ B
    · exact Or.inr (Or.inl (disjoint_compl_right_iff.mpr hsub))
    · obtain ⟨x, hxA, hxB⟩ := not_subset.mp hsub
      refine Or.inl (disjoint_left.mpr fun y hy hyB => hxB ?_)
      rwa [card_le_one.mp hA' x hxA y hy]
  rcases h with h | h
  · exact key A h
  · exact compatible_compl_left.mp (key Aᶜ h)

-- Two incompatible splits are nontrivial.
private theorem card_of_not_compatible {A B : Finset α} (h : ¬ Compatible A B) :
    2 ≤ A.card ∧ 2 ≤ Aᶜ.card := by
  by_contra h'
  exact h (compatible_of_card_le_one (by omega))

private theorem compatible_self (A : Finset α) : Compatible A A :=
  Or.inr (Or.inl disjoint_compl_right)

private theorem compatible_compl_self (A : Finset α) : Compatible A Aᶜ :=
  Or.inl disjoint_compl_right

private theorem map_compl (π : Equiv.Perm α) (A : Finset α) :
    π.finsetCongr Aᶜ = (π.finsetCongr A)ᶜ := by
  ext x
  simp [Equiv.finsetCongr_apply, mem_map_equiv]

private theorem compatible_map (π : Equiv.Perm α) {A B : Finset α} :
    Compatible (π.finsetCongr A) (π.finsetCongr B) ↔ Compatible A B := by
  unfold Compatible
  rw [← map_compl, ← map_compl]
  simp only [Equiv.finsetCongr_apply, disjoint_map]

/-- **Relabelling the taxa of an unrooted tree.** For a finite set of taxa $\alpha$, a permutation
$\pi$ of $\alpha$ and an unrooted phylogenetic tree $T$ on $\alpha$ (represented by its nontrivial
splits, both sides stored), $\pi(T)$ is the tree whose splits have the sides
$\pi(A) = \{\pi(x) : x \in A\}$ for the sides $A$ of the splits of $T$.

Source: introduced here, for the trees $\pi(T)$ of [M. Fischer and M. Hendriksen, *A survey of the
monotonicity and non-contradiction of consensus methods and supertree methods* (proof of
Theorem 3.18, p. 18)][fischer2025monotonicity], where $\pi(T)$ is $T$ with its leaves permuted by
$\pi$. -/
def UnrootedTree.relabel (π : Equiv.Perm α) (T : UnrootedTree α) : UnrootedTree α :=
  ⟨T.1.map π.finsetCongr.toEmbedding, by
    obtain ⟨hcl, hsz, hcomp⟩ := T.2
    refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC D hD => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := mem_map.mp hC
      exact mem_map.mpr ⟨Aᶜ, hcl A hA, map_compl π A⟩
    · obtain ⟨A, hA, rfl⟩ := mem_map.mp hC
      simp only [Equiv.coe_toEmbedding]
      rw [← map_compl]
      simpa [Equiv.finsetCongr_apply, card_map] using hsz A hA
    · obtain ⟨A, hA, rfl⟩ := mem_map.mp hC
      obtain ⟨B, hB, rfl⟩ := mem_map.mp hD
      exact (compatible_map π).mpr (hcomp A hA B hB)⟩

-- The splits of a relabelled unrooted tree.
theorem UnrootedTree.mem_relabel {π : Equiv.Perm α} {T : UnrootedTree α} {C : Finset α} :
    C ∈ (T.relabel π).1 ↔ C.map π.symm.toEmbedding ∈ T.1 := by
  simp [UnrootedTree.relabel, mem_map_equiv, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply]

-- The star tree, with no nontrivial split.
private def star : UnrootedTree α :=
  ⟨∅, by simp [IsTreeSplits]⟩

-- Adding to a tree a nontrivial split compatible with it gives a tree.
private def insertSplit (T : UnrootedTree α) (A : Finset α) (hA : 2 ≤ A.card ∧ 2 ≤ Aᶜ.card)
    (hc : IsCompatibleWith A T) : UnrootedTree α :=
  ⟨insert A (insert Aᶜ T.1), by
    obtain ⟨hcl, hsz, hcomp⟩ := T.2
    refine ⟨fun B hB => ?_, fun B hB => ?_, fun B hB D hD => ?_⟩
    · rcases mem_insert.mp hB with rfl | hB
      · exact mem_insert_of_mem (mem_insert_self _ _)
      rcases mem_insert.mp hB with rfl | hB
      · rw [compl_compl]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (hcl B hB))
    · rcases mem_insert.mp hB with rfl | hB
      · exact hA
      rcases mem_insert.mp hB with rfl | hB
      · rw [compl_compl]
        exact ⟨hA.2, hA.1⟩
      · exact hsz B hB
    · rcases mem_insert.mp hB with rfl | hB <;> rcases mem_insert.mp hD with rfl | hD
      · exact compatible_self _
      · rcases mem_insert.mp hD with rfl | hD
        · exact compatible_compl_self _
        · exact hc D hD
      · rcases mem_insert.mp hB with rfl | hB
        · exact compatible_compl_left.mpr (compatible_self _)
        · exact (hc B hB).symm
      · rcases mem_insert.mp hB with rfl | hB <;> rcases mem_insert.mp hD with rfl | hD
        · exact compatible_self _
        · exact compatible_compl_left.mpr (hc D hD)
        · exact compatible_compl_right.mpr (hc B hB).symm
        · exact hcomp B hB D hD⟩

private theorem mem_insertSplit {T : UnrootedTree α} {A : Finset α} {hA hc} {D : Finset α} :
    D ∈ (insertSplit T A hA hc).1 ↔ D = A ∨ D = Aᶜ ∨ D ∈ T.1 := by
  simp [insertSplit]

private theorem le_insertSplit (T : UnrootedTree α) (A : Finset α) (hA hc) :
    T ≤ insertSplit T A hA hc :=
  fun _ hD => mem_insert_of_mem (mem_insert_of_mem hD)

private theorem star_le (T : UnrootedTree α) : star ≤ T := by
  intro D hD
  simp [star] at hD

end Trees

/-! ### Properties of consensus methods for unrooted trees -/

section Properties

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type*}

/-- **Neutral consensus methods for unrooted trees.** For a finite set of taxa $\alpha$, let a set
$\iota$ index profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits). A consensus method $\phi$, a map from such profiles to
trees, is neutral when relabelling the taxa of every tree of a profile by a permutation $\pi$ of
$\alpha$ relabels its tree in the same way: $\phi((\pi(T_i))_i) = \pi(\phi((T_i)_i))$, where
$\pi(T)$ is the tree whose splits are the images under $\pi$ of the splits of $T$.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa, as one of the three properties of a regular method
that it credits to Bryant, Francis and Steel. -/
def IsNeutral (φ : (ι → UnrootedTree α) → UnrootedTree α) : Prop :=
  ∀ (π : Equiv.Perm α) (P : ι → UnrootedTree α),
    φ (fun i => (P i).relabel π) = (φ P).relabel π

-- `IsNeutral`, unfolded.
theorem isNeutral_iff {φ : (ι → UnrootedTree α) → UnrootedTree α} :
    IsNeutral φ ↔ ∀ (π : Equiv.Perm α) (P : ι → UnrootedTree α),
      φ (fun i => (P i).relabel π) = (φ P).relabel π :=
  Iff.rfl

/-- **Regular consensus methods for unrooted trees.** For a finite set of taxa $\alpha$, let a set
$\iota$ index profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits). A consensus method $\phi$, a map from such profiles to
trees, is regular when it is unanimous (a profile of copies of one tree $T$ is sent to $T$),
anonymous (reordering a profile by a bijection of $\iota$ does not change its tree) and neutral
(relabelling the taxa of every tree of a profile by a permutation of $\alpha$ relabels its tree in
the same way).

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa and credits it to Bryant, Francis and Steel. -/
def IsRegular (φ : (ι → UnrootedTree α) → UnrootedTree α) : Prop :=
  IsUnanimous φ ∧ IsAnonymous φ ∧ IsNeutral φ

-- `IsRegular`, unfolded.
theorem isRegular_iff {φ : (ι → UnrootedTree α) → UnrootedTree α} :
    IsRegular φ ↔ IsUnanimous φ ∧ IsAnonymous φ ∧ IsNeutral φ :=
  Iff.rfl

/-- **Co-Pareto consensus methods for unrooted trees.** For a finite set of taxa $\alpha$, let a
set $\iota$ index profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits). A consensus method $\phi$, a map from such profiles to
trees, is co-Pareto when every split of $\phi((T_i)_i)$ is a split of at least one tree $T_i$ of
the profile.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 4)][fischer2025monotonicity], which defines it for consensus methods on profiles of any
number $k \ge 1$ of trees on any set of taxa. -/
def IsCoPareto (φ : (ι → UnrootedTree α) → UnrootedTree α) : Prop :=
  ∀ P A, A ∈ (φ P).1 → ∃ i, A ∈ (P i).1

-- `IsCoPareto`, unfolded.
theorem isCoPareto_iff {φ : (ι → UnrootedTree α) → UnrootedTree α} :
    IsCoPareto φ ↔ ∀ P A, A ∈ (φ P).1 → ∃ i, A ∈ (P i).1 :=
  Iff.rfl

/-- **Non-contradictory consensus methods for unrooted trees.** For a finite set of taxa $\alpha$,
let a set $\iota$ index profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$
(each represented by its nontrivial splits). A consensus method $\phi$, a map from such profiles to
trees, is non-contradictory when every split of $\phi((T_i)_i)$ is compatible with at least one
tree $T_i$ of the profile, that is, with every split of $T_i$.

Source: introduced here, for profiles indexed by $\iota$, from [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(Definition 2.3, p. 5)][fischer2025monotonicity], which defines it for consensus methods on
profiles of any number $k \ge 1$ of trees on any set of taxa. -/
def IsNonContradictory (φ : (ι → UnrootedTree α) → UnrootedTree α) : Prop :=
  ∀ P A, A ∈ (φ P).1 → ∃ i, IsCompatibleWith A (P i)

-- `IsNonContradictory`, unfolded.
theorem isNonContradictory_iff {φ : (ι → UnrootedTree α) → UnrootedTree α} :
    IsNonContradictory φ ↔ ∀ P A, A ∈ (φ P).1 → ∃ i, IsCompatibleWith A (P i) :=
  Iff.rfl

/-- **Co-Pareto consensus methods for unrooted trees are non-contradictory.** For a finite set of
taxa $\alpha$ and profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits) indexed by a set $\iota$, a consensus method $\phi$ such
that every split of $\phi((T_i)_i)$ is a split of some $T_i$ is non-contradictory: every split of
$\phi((T_i)_i)$ is compatible with every split of some $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.4, p. 8, and Theorem 3.8,
p. 10)][fischer2025monotonicity]. -/
theorem IsCoPareto.isNonContradictory {φ : (ι → UnrootedTree α) → UnrootedTree α}
    (h : IsCoPareto φ) : IsNonContradictory φ := by
  intro P A hA
  obtain ⟨i, hi⟩ := h P A hA
  exact ⟨i, isCompatibleWith_of_mem hi⟩

end Properties

/-! ### Refinements and monotonic consensus methods -/

section Refinement

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type*}

/-- **A compatible split that is not a split of a tree is contradicted by a refinement.** For a
finite set of taxa $\alpha$, let $T$ be an unrooted phylogenetic tree on $\alpha$ (represented by
its nontrivial splits) and $A \mid \alpha \setminus A$ a split with at least two taxa on each side
that is not a split of $T$ but is compatible with every split of $T$. Then some tree $T'$ refining
$T$ (every split of $T$ is a split of $T'$) has a split not compatible with
$A \mid \alpha \setminus A$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Lemma 3.17, p. 17)][fischer2025monotonicity], which
states it for a split $\sigma$ not in the set $\Sigma(T)$ of all splits of $T$, trivial ones
included; such a split is nontrivial. -/
theorem exists_le_not_isCompatibleWith (T : UnrootedTree α) {A : Finset α}
    (hA : 2 ≤ A.card ∧ 2 ≤ Aᶜ.card) (hAT : A ∉ T.1) (hcomp : IsCompatibleWith A T) :
    ∃ T' : UnrootedTree α, T ≤ T' ∧ ¬ IsCompatibleWith A T' := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a ∈ Aᶜ := card_pos.mp (by omega)
  have haA : a ∉ A := mem_compl.mp ha
  have hU : (univ : Finset α).Nonempty := ⟨a, mem_univ a⟩
  -- The rooted tree whose clusters are `α`, `α \ {a}`, the singletons and the sides of the splits
  -- of `T` not containing `a`.
  let F : Finset (Finset α) := insert (univ.erase a) (T.1.filter (a ∉ ·))
  have hmemF : ∀ C ∈ F, a ∉ C := by
    intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact notMem_erase a univ
    · exact (mem_filter.mp hC).2
  have hlamT : ∀ C ∈ T.1.filter (a ∉ ·), ∀ D ∈ T.1.filter (a ∉ ·),
      C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := fun C hC D hD =>
    (compatible_iff_nested_or_disjoint (mem_filter.mp hC).2 (mem_filter.mp hD).2).mp
      (T.2.2.2 C (mem_filter.mp hC).1 D (mem_filter.mp hD).1)
  have hsubE : ∀ C ∈ F, C ⊆ univ.erase a := fun C hC x hx =>
    mem_erase.mpr ⟨fun h => hmemF C hC (h ▸ hx), mem_univ x⟩
  have hF : ∀ C ∈ F, C.Nonempty ∧ C ⊆ univ := by
    intro C hC
    refine ⟨?_, subset_univ C⟩
    rcases mem_insert.mp hC with rfl | hC
    · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < A.card)
      exact ⟨y, mem_erase.mpr ⟨fun h => haA (h ▸ hy), mem_univ y⟩⟩
    · exact card_pos.mp (by have := (T.2.2.1 C (mem_filter.mp hC).1).1; omega)
  have hlamF : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
    intro C hC D hD
    rcases mem_insert.mp hC with rfl | hC'
    · exact Or.inr (Or.inl (hsubE D hD))
    rcases mem_insert.mp hD with rfl | hD'
    · exact Or.inl (hsubE C hC)
    exact hlamT C hC' D hD'
  let H : Hierarchy α := ⟨insert univ (F ∪ univ.image ({·})), isHierarchy_completion hU hF hlamF⟩
  have hAH : A ∉ H.1 := by
    simp only [H, mem_insert, mem_union, mem_image, mem_univ, true_and, not_or, not_exists]
    refine ⟨fun h => haA (h ▸ mem_univ a), ?_, fun x h => ?_⟩
    · intro hAF
      rcases mem_insert.mp hAF with h | h
      · have : Aᶜ = {a} := by
          rw [h]
          ext y
          simp [eq_comm]
        have := hA.2
        rw [‹Aᶜ = {a}›, card_singleton] at this
        omega
      · exact hAT (mem_filter.mp h).1
    · have := hA.1
      rw [← h, card_singleton] at this
      omega
  have hcompH : ConsensusMonotonicity.IsCompatibleWith A H := by
    refine ConsensusMonotonicity.isCompatibleWith_iff.mpr fun D hD => ?_
    simp only [H, mem_insert, mem_union, mem_image, mem_univ, true_and] at hD
    rcases hD with rfl | hD | ⟨x, rfl⟩
    · exact Or.inl (subset_univ A)
    · rcases mem_insert.mp hD with rfl | hD
      · exact Or.inl fun y hy => mem_erase.mpr ⟨fun h => haA (h ▸ hy), mem_univ y⟩
      · exact (compatible_iff_nested_or_disjoint haA (mem_filter.mp hD).2).mp
          (hcomp D (mem_filter.mp hD).1)
    · by_cases hx : x ∈ A
      · exact Or.inr (Or.inl (singleton_subset_iff.mpr hx))
      · exact Or.inr (Or.inr (disjoint_singleton_right.mpr hx))
  have hS : univ.erase a ∈ H.1 := mem_insert_of_mem (mem_union_left _ (mem_insert_self _ _))
  have hAS : A ⊆ univ.erase a := fun y hy => mem_erase.mpr ⟨fun h => haA (h ▸ hy), mem_univ y⟩
  obtain ⟨D, hDS, hDH, hcross⟩ :=
    exists_crossing_subset H (card_pos.mp (by omega)) hAH hcompH hS hAS
  have haD : a ∉ D := fun h => notMem_erase a univ (hDS h)
  simp only [not_or] at hcross
  obtain ⟨hAD, hDA, hdisj⟩ := hcross
  -- `D` is the side of a nontrivial split.
  have hDsz : 2 ≤ D.card ∧ 2 ≤ Dᶜ.card := by
    obtain ⟨y, hyD, hyA⟩ := not_subset.mp hDA
    obtain ⟨z, hzA, hzD⟩ := not_disjoint_iff.mp hdisj
    obtain ⟨w, hwA, hwD⟩ := not_subset.mp hAD
    refine ⟨?_, ?_⟩
    · have hyz : y ≠ z := fun h => hyA (h ▸ hzA)
      calc 2 = ({y, z} : Finset α).card := (card_pair hyz).symm
        _ ≤ D.card := card_le_card (insert_subset hyD (singleton_subset_iff.mpr hzD))
    · have haw : a ≠ w := fun h => haA (h ▸ hwA)
      calc 2 = ({a, w} : Finset α).card := (card_pair haw).symm
        _ ≤ Dᶜ.card := card_le_card (insert_subset (mem_compl.mpr haD)
            (singleton_subset_iff.mpr (mem_compl.mpr hwD)))
  -- `D` is compatible with every split of `T`.
  have hDT : IsCompatibleWith D T := by
    intro B hB
    by_cases haB : a ∈ B
    · have hBc : Bᶜ ∈ H.1 := mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
        (mem_filter.mpr ⟨T.2.1 B hB, fun h => mem_compl.mp h haB⟩)))
      refine compatible_compl_right.mp ((compatible_iff_nested_or_disjoint haD
        (fun h => mem_compl.mp h haB)).mpr ?_)
      rcases ConsensusMonotonicity.isCompatibleWith_iff.mp hDH _ hBc with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have hBH : B ∈ H.1 := mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
        (mem_filter.mpr ⟨hB, haB⟩)))
      refine (compatible_iff_nested_or_disjoint haD haB).mpr ?_
      rcases ConsensusMonotonicity.isCompatibleWith_iff.mp hDH _ hBH with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  refine ⟨insertSplit T D hDsz hDT, le_insertSplit _ _ _ _, fun h => ?_⟩
  have hc := h D (mem_insert_self _ _)
  rcases (compatible_iff_nested_or_disjoint haA haD).mp hc with h' | h' | h'
  · exact hAD h'
  · exact hDA h'
  · exact hdisj h'

/-- **Monotonic, non-contradictory consensus methods for unrooted trees are co-Pareto.** For a
finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic
trees on $\alpha$ (each represented by its nontrivial splits), indexed by a set $\iota$, to trees.
If $\phi$ is monotonic ($T'_i$ refining $T_i$ for every $i$ implies that $\phi((T'_i)_i)$ refines
$\phi((T_i)_i)$, where $T'$ refines $T$ when every split of $T$ is a split of $T'$) and
non-contradictory (every split of $\phi((T_i)_i)$ is compatible with every split of some $T_i$),
then it is co-Pareto: every split of $\phi((T_i)_i)$ is a split of at least one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.16, p. 17)][fischer2025monotonicity]. -/
theorem IsNonContradictory.isCoPareto {φ : (ι → UnrootedTree α) → UnrootedTree α}
    (hmono : Monotone φ) (hnc : IsNonContradictory φ) : IsCoPareto φ := by
  classical
  intro P A hA
  by_contra hno'
  have hno : ∀ i, A ∉ (P i).1 := fun i hi => hno' ⟨i, hi⟩
  have hAsz := (φ P).2.2.1 A hA
  have key : ∀ i, ∃ T', P i ≤ T' ∧ ¬ IsCompatibleWith A T' := by
    intro i
    by_cases h : IsCompatibleWith A (P i)
    · exact exists_le_not_isCompatibleWith (P i) hAsz (hno i) h
    · exact ⟨P i, le_rfl, h⟩
  choose P' hle hnot using key
  obtain ⟨i, hi⟩ := hnc P' A (hmono hle hA)
  exact hnot i hi

/-- **A split incompatible with a compatible split is not a split of a monotonic, unanimous
consensus tree.** For a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$
of unrooted phylogenetic trees on $\alpha$ (each represented by its nontrivial splits), indexed by
a set $\iota$, to trees, and let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$ implies
that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every split of $T$ is a
split of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). If a split
$A_1 \mid \alpha \setminus A_1$ is compatible with every split of every $T_i$, and a split
$A_2 \mid \alpha \setminus A_2$ is not compatible with it, then $A_2$ is not a side of a split of
$\phi((T_i)_i)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.12, p. 15)][fischer2025monotonicity]. -/
theorem notMem_of_isCompatibleWith {φ : (ι → UnrootedTree α) → UnrootedTree α}
    (hmono : Monotone φ) (hu : IsUnanimous φ) (P : ι → UnrootedTree α) {A₁ A₂ : Finset α}
    (h₁ : ∀ i, IsCompatibleWith A₁ (P i)) (h₁₂ : ¬ Compatible A₁ A₂) : A₂ ∉ (φ P).1 := by
  intro h₂
  have hsz := card_of_not_compatible h₁₂
  let T := insertSplit star A₁ hsz (fun B hB => by simp [star] at hB)
  let P' : ι → UnrootedTree α := fun i => insertSplit (P i) A₁ hsz (h₁ i)
  have hle : P ≤ P' := fun i => le_insertSplit _ _ _ _
  have hT : (fun _ => T) ≤ P' := by
    intro i D hD
    rcases mem_insertSplit.mp hD with h | h | h
    · exact mem_insertSplit.mpr (Or.inl h)
    · exact mem_insertSplit.mpr (Or.inr (Or.inl h))
    · exact mem_insertSplit.mpr (Or.inr (Or.inr (star_le (P i) h)))
  have hA₁ : A₁ ∈ (φ P').1 := by
    have h := hmono hT
    rw [isUnanimous_iff.mp hu T] at h
    exact h (mem_insertSplit.mpr (Or.inl rfl))
  exact h₁₂ ((φ P').2.2.2 A₁ hA₁ A₂ (hmono hle h₂))

/-- **Two incompatible compatible splits are not splits of a monotonic, unanimous consensus
tree.** For a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of
unrooted phylogenetic trees on $\alpha$ (each represented by its nontrivial splits), indexed by a
set $\iota$, to trees, and let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$ implies
that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every split of $T$ is a
split of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). If two splits
$A_1 \mid \alpha \setminus A_1$ and $A_2 \mid \alpha \setminus A_2$ are each compatible with every
split of every $T_i$ but not with each other, then neither $A_1$ nor $A_2$ is a side of a split of
$\phi((T_i)_i)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Corollary 3.13, pp. 15–16)][fischer2025monotonicity],
which states it for regular consensus methods (unanimous, anonymous and neutral); the statement for
monotonic, unanimous methods is derived here. -/
theorem notMem_and_notMem_of_isCompatibleWith {φ : (ι → UnrootedTree α) → UnrootedTree α}
    (hmono : Monotone φ) (hu : IsUnanimous φ) (P : ι → UnrootedTree α) {A₁ A₂ : Finset α}
    (h₁ : ∀ i, IsCompatibleWith A₁ (P i)) (h₂ : ∀ i, IsCompatibleWith A₂ (P i))
    (h₁₂ : ¬ Compatible A₁ A₂) : A₁ ∉ (φ P).1 ∧ A₂ ∉ (φ P).1 :=
  ⟨notMem_of_isCompatibleWith hmono hu P h₂ fun h => h₁₂ h.symm,
    notMem_of_isCompatibleWith hmono hu P h₁ h₁₂⟩

end Refinement

/-! ### Strict, majority-rule and loose consensus of unrooted trees -/

section Consensus

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Strict consensus of unrooted trees.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each represented by its
nontrivial splits), indexed by a nonempty finite set $\iota$ (repetitions allowed), the strict
consensus tree is the tree whose splits are the splits of every $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Definition 2.4, p. 5)][fischer2025monotonicity]. -/
def strictConsensus (P : ι → UnrootedTree α) : UnrootedTree α :=
  ⟨univ.filter fun A => ∀ i, A ∈ (P i).1, by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun i => (P i).2.1 A ((mem_filter.mp hA).2 i)⟩
    · exact (P i₀).2.2.1 A ((mem_filter.mp hA).2 i₀)
    · exact (P i₀).2.2.2 A ((mem_filter.mp hA).2 i₀) B ((mem_filter.mp hB).2 i₀)⟩

-- The splits of `strictConsensus`.
theorem mem_strictConsensus {P : ι → UnrootedTree α} {A : Finset α} :
    A ∈ (strictConsensus P).1 ↔ ∀ i, A ∈ (P i).1 := by
  simp [strictConsensus]

omit [Fintype ι] [Nonempty ι] in
private theorem filter_compl (P : ι → UnrootedTree α) (s : Finset ι) (A : Finset α) :
    (s.filter fun i => Aᶜ ∈ (P i).1) = s.filter fun i => A ∈ (P i).1 :=
  filter_congr fun i _ => ⟨fun h => compl_compl A ▸ (P i).2.1 _ h, (P i).2.1 A⟩

/-- **Majority-rule consensus of unrooted trees.** For a finite set of taxa $\alpha$, a real
number $p > 50$, and a profile $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$
(each represented by its nontrivial splits), indexed by a nonempty finite set $\iota$ with $k$
elements (repetitions allowed), the majority-rule consensus tree $\mathrm{MR}_p$ is the tree whose
splits are the nontrivial splits of at least $p\%$ of the trees: of $T_i$ for at least $pk/100$ of
the indices $i$. For $p > 100$ it has no nontrivial split.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Definition 2.4, p. 5)][fischer2025monotonicity], which
defines it for $p > 50$ on all splits, trivial splits included. -/
noncomputable def majorityRule (p : ℝ) (hp : 50 < p) (P : ι → UnrootedTree α) :
    UnrootedTree α :=
  ⟨univ.filter fun A => p * Fintype.card ι ≤ 100 * (univ.filter fun i => A ∈ (P i).1).card, by
    classical
    have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hsome : ∀ A : Finset α,
        p * Fintype.card ι ≤ 100 * (univ.filter fun i => A ∈ (P i).1).card → ∃ i, A ∈ (P i).1 := by
      intro A hA
      have hc : (0 : ℝ) < (univ.filter fun i => A ∈ (P i).1).card := by nlinarith
      obtain ⟨i, hi⟩ := card_pos.mp (by exact_mod_cast hc)
      exact ⟨i, (mem_filter.mp hi).2⟩
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
    · rw [mem_filter] at hA ⊢
      rw [filter_compl]
      exact ⟨mem_univ _, hA.2⟩
    · obtain ⟨i, hi⟩ := hsome A (mem_filter.mp hA).2
      exact (P i).2.2.1 A hi
    · have hA' := (mem_filter.mp hA).2
      have hB' := (mem_filter.mp hB).2
      have hsum : (Fintype.card ι : ℝ) < ((univ.filter fun i => A ∈ (P i).1).card : ℝ) +
          ((univ.filter fun i => B ∈ (P i).1).card : ℝ) := by nlinarith
      obtain ⟨i, hi⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
        (by rw [card_univ]; exact_mod_cast hsum :
          #(univ : Finset ι) < #(univ.filter fun i => A ∈ (P i).1) +
            #(univ.filter fun i => B ∈ (P i).1))
      rw [mem_inter, mem_filter, mem_filter] at hi
      exact (P i).2.2.2 A hi.1.2 B hi.2.2⟩

-- The splits of `majorityRule`.
theorem mem_majorityRule {p : ℝ} {hp : 50 < p} {P : ι → UnrootedTree α} {A : Finset α} :
    A ∈ (majorityRule p hp P).1 ↔
      p * Fintype.card ι ≤ 100 * (univ.filter fun i => A ∈ (P i).1).card := by
  simp [majorityRule]

/-- **Loose consensus of unrooted trees.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each represented by its
nontrivial splits), indexed by a finite set $\iota$ (repetitions allowed), the loose (or
semi-strict) consensus tree is the tree whose splits are the splits of at least one $T_i$ that are
compatible with every split of every tree $T_j$ of the profile.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Definition 2.4, p. 5)][fischer2025monotonicity]. -/
def looseConsensus (P : ι → UnrootedTree α) : UnrootedTree α :=
  ⟨univ.filter fun A => (∃ i, A ∈ (P i).1) ∧ ∀ j, ∀ B ∈ (P j).1,
      Disjoint A B ∨ Disjoint A Bᶜ ∨ Disjoint Aᶜ B ∨ Disjoint Aᶜ Bᶜ, by
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
    · obtain ⟨⟨i, hi⟩, hc⟩ := (mem_filter.mp hA).2
      exact mem_filter.mpr ⟨mem_univ _, ⟨i, (P i).2.1 A hi⟩,
        fun j B hB => compatible_compl_left.mpr (hc j B hB)⟩
    · obtain ⟨⟨i, hi⟩, -⟩ := (mem_filter.mp hA).2
      exact (P i).2.2.1 A hi
    · obtain ⟨⟨j, hj⟩, -⟩ := (mem_filter.mp hB).2
      exact (mem_filter.mp hA).2.2 j B hj⟩

omit [Nonempty ι] in
-- The splits of `looseConsensus`.
theorem mem_looseConsensus {P : ι → UnrootedTree α} {A : Finset α} :
    A ∈ (looseConsensus P).1 ↔ (∃ i, A ∈ (P i).1) ∧ ∀ j, IsCompatibleWith A (P j) := by
  simp [looseConsensus, IsCompatibleWith, Compatible]

/-- **Strict consensus of unrooted trees is monotonic.** For a finite set of taxa $\alpha$ and
profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each represented by its
nontrivial splits) indexed by a nonempty finite set $\iota$, if $T'_i$ refines $T_i$ for every $i$
(every split of $T_i$ is a split of $T'_i$), then the strict consensus tree of $(T'_i)_i$ refines
that of $(T_i)_i$; the strict consensus tree has as splits the splits of every tree of the profile.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.1, p. 7)][fischer2025monotonicity], which
credits it to McMorris and Powers and to McMorris and Neumann. -/
theorem monotone_strictConsensus :
    Monotone (strictConsensus : (ι → UnrootedTree α) → UnrootedTree α) := by
  intro P P' h A hA
  rw [mem_strictConsensus] at hA ⊢
  exact fun i => h i (hA i)

/-- **Majority-rule consensus of unrooted trees is monotonic.** For a finite set of taxa $\alpha$,
a real number $p > 50$ and profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on
$\alpha$ (each represented by its nontrivial splits) indexed by a nonempty finite set $\iota$, if
$T'_i$ refines $T_i$ for every $i$ (every split of $T_i$ is a split of $T'_i$), then the
majority-rule consensus tree $\mathrm{MR}_p$ of $(T'_i)_i$ refines that of $(T_i)_i$;
$\mathrm{MR}_p$ has as splits the nontrivial splits of at least $p\%$ of the trees of the profile,
counted with repetition.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.1, p. 7)][fischer2025monotonicity], which
credits it to McMorris and Powers and to McMorris and Neumann. -/
theorem monotone_majorityRule (p : ℝ) (hp : 50 < p) :
    Monotone (majorityRule (α := α) (ι := ι) p hp) := by
  intro P P' h A hA
  rw [mem_majorityRule] at hA ⊢
  have hcard : (univ.filter fun i => A ∈ (P i).1).card ≤
      (univ.filter fun i => A ∈ (P' i).1).card :=
    card_le_card (monotone_filter_right _ fun i _ hi => h i hi)
  calc p * Fintype.card ι ≤ 100 * (univ.filter fun i => A ∈ (P i).1).card := hA
    _ ≤ 100 * (univ.filter fun i => A ∈ (P' i).1).card := by
      gcongr

/-- **Strict, majority-rule and loose consensus of unrooted trees are co-Pareto.** For a finite set
of taxa $\alpha$ and a profile $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$
(each represented by its nontrivial splits) indexed by a nonempty finite set $\iota$, every split
of the strict consensus tree, of the majority-rule consensus tree $\mathrm{MR}_p$ for any real
$p > 50$, and of the loose consensus tree is a split of at least one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.4, p. 8)][fischer2025monotonicity].
-/
theorem isCoPareto_consensus :
    IsCoPareto (strictConsensus : (ι → UnrootedTree α) → UnrootedTree α) ∧
      (∀ (p : ℝ) (hp : 50 < p), IsCoPareto (majorityRule (α := α) (ι := ι) p hp)) ∧
      IsCoPareto (looseConsensus : (ι → UnrootedTree α) → UnrootedTree α) := by
  refine ⟨fun P A hA => ?_, fun p hp P A hA => ?_, fun _ _ hA => (mem_looseConsensus.mp hA).1⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, mem_strictConsensus.mp hA i₀⟩
  · have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hA' := mem_majorityRule.mp hA
    have hc : (0 : ℝ) < (univ.filter fun i => A ∈ (P i).1).card := by nlinarith
    obtain ⟨i, hi⟩ := card_pos.mp (by exact_mod_cast hc)
    exact ⟨i, (mem_filter.mp hi).2⟩

/-- **Strict, majority-rule and loose consensus of unrooted trees are non-contradictory.** For a
finite set of taxa $\alpha$ and a profile $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on
$\alpha$ (each represented by its nontrivial splits) indexed by a nonempty finite set $\iota$,
every split of the strict consensus tree, of the majority-rule consensus tree $\mathrm{MR}_p$ for
any real $p > 50$, and of the loose consensus tree is compatible with every split of at least one
$T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.4, p. 8)][fischer2025monotonicity]. -/
theorem isNonContradictory_consensus :
    IsNonContradictory (strictConsensus : (ι → UnrootedTree α) → UnrootedTree α) ∧
      (∀ (p : ℝ) (hp : 50 < p), IsNonContradictory (majorityRule (α := α) (ι := ι) p hp)) ∧
      IsNonContradictory (looseConsensus : (ι → UnrootedTree α) → UnrootedTree α) :=
  ⟨isCoPareto_consensus.1.isNonContradictory,
    fun p hp => (isCoPareto_consensus.2.1 p hp).isNonContradictory,
    isCoPareto_consensus.2.2.isNonContradictory⟩

/-- **Strict and majority-rule consensus of unrooted trees are regular.** For a finite set of taxa
$\alpha$ and profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits) indexed by a nonempty finite set $\iota$, strict consensus
and, for every real number $p$ with $50 < p \le 100$, majority-rule consensus $\mathrm{MR}_p$ are
unanimous (a profile of
copies of one tree $T$ is sent to $T$), anonymous (reordering a profile by a bijection of $\iota$
does not change its tree) and neutral (relabelling the taxa of every tree of a profile by a
permutation of $\alpha$ relabels its tree in the same way).

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Remark, p. 5, and §3.3.1, p. 16)
][fischer2025monotonicity], which credits the regularity of strict and majority-rule consensus to
Bryant, Francis and Steel. -/
theorem isRegular_consensus :
    IsRegular (strictConsensus : (ι → UnrootedTree α) → UnrootedTree α) ∧
      ∀ (p : ℝ) (hp : 50 < p), p ≤ 100 → IsRegular (majorityRule (α := α) (ι := ι) p hp) := by
  refine ⟨⟨isUnanimous_iff.mpr fun T => Subtype.ext ?_,
      isAnonymous_iff.mpr fun σ P => Subtype.ext ?_, fun π P => Subtype.ext ?_⟩,
    fun p hp hp100 => ⟨isUnanimous_iff.mpr fun T => Subtype.ext ?_,
      isAnonymous_iff.mpr fun σ P => Subtype.ext ?_, fun π P => Subtype.ext ?_⟩⟩ <;>
    ext A
  · simp only [mem_strictConsensus, forall_const]
  · simp only [mem_strictConsensus, Function.comp_apply]
    exact (σ.surjective.forall (p := fun i => A ∈ (P i).1)).symm
  · simp only [mem_strictConsensus, UnrootedTree.mem_relabel]
  · rw [mem_majorityRule]
    by_cases hA : A ∈ T.1
    · rw [filter_true_of_mem fun _ _ => hA, card_univ]
      exact iff_of_true (mul_le_mul_of_nonneg_right hp100 (Nat.cast_nonneg _)) hA
    · rw [filter_false_of_mem fun _ _ => hA, card_empty, Nat.cast_zero, mul_zero]
      have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
      exact iff_of_false (not_le.mpr (mul_pos (by linarith) hk)) hA
  · have hcard : (univ.filter fun i => A ∈ ((P ∘ σ) i).1).card =
        (univ.filter fun i => A ∈ (P i).1).card := card_equiv σ fun i => by simp
    rw [mem_majorityRule, mem_majorityRule, hcard]
  · simp only [mem_majorityRule, UnrootedTree.mem_relabel]

omit [Nonempty ι] in
/-- **Loose consensus of unrooted trees is not monotonic.** For a finite set of taxa $\alpha$ with
at least four elements and a finite set $\iota$ with at least two elements, there are profiles
$(T_i)_{i \in \iota}$ and $(T'_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits) such that $T'_i$ refines $T_i$ for every $i$ (every split of
$T_i$ is a split of $T'_i$) but the loose consensus tree of $(T'_i)_i$ does not refine that of
$(T_i)_i$; the loose consensus tree has as splits the splits of some tree of the profile that are
compatible with every split of every tree of the profile. Both bounds are needed: on fewer than
four taxa the star tree is the only unrooted tree, and loose consensus of one tree is that tree.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.2, p. 7)][fischer2025monotonicity], whose
counterexample has four taxa and two trees; the statement for any $\alpha$ with at least four
elements and any $\iota$ with at least two elements is derived here. -/
theorem not_monotone_looseConsensus (hα : 4 ≤ Fintype.card α) (hι : 2 ≤ Fintype.card ι) :
    ¬ Monotone (looseConsensus : (ι → UnrootedTree α) → UnrootedTree α) := by
  classical
  intro hmono
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card α)
  obtain ⟨d, -, hd⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({a, b, c} : Finset α)) (t := univ)
    (lt_of_le_of_lt card_le_three (by rw [card_univ]; omega))
  simp only [mem_insert, mem_singleton, not_or] at hd
  obtain ⟨hda, hdb, hdc⟩ := hd
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.mp hι
  have hsz : ∀ x y z w : α, x ≠ y → z ≠ w → z ≠ x → z ≠ y → w ≠ x → w ≠ y →
      2 ≤ ({x, y} : Finset α).card ∧ 2 ≤ ({x, y} : Finset α)ᶜ.card := by
    intro x y z w hxy hzw hzx hzy hwx hwy
    refine ⟨(card_pair hxy).ge, ?_⟩
    calc 2 = ({z, w} : Finset α).card := (card_pair hzw).symm
      _ ≤ _ := card_le_card fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [*]
  have h₁ := hsz a b c d hab (Ne.symm hdc) hac.symm hbc.symm hda hdb
  have h₂ := hsz b c a d hbc (Ne.symm hda) hab hac hdb hdc
  let T₁ := insertSplit star {a, b} h₁ (fun B hB => by simp [star] at hB)
  let T₂ := insertSplit star {b, c} h₂ (fun B hB => by simp [star] at hB)
  let P : ι → UnrootedTree α := fun i => if i = i₀ then T₁ else star
  let P' : ι → UnrootedTree α := fun i => if i = i₀ then T₁ else T₂
  have hle : P ≤ P' := by
    intro i
    by_cases h : i = i₀
    · simp only [P, P', h, ↓reduceIte]
      exact le_rfl
    · simp only [P, P', h, ↓reduceIte]
      exact star_le _
  have hmem : {a, b} ∈ (looseConsensus P).1 := by
    refine mem_looseConsensus.mpr ⟨⟨i₀, ?_⟩, fun j => ?_⟩
    · simp only [P, ↓reduceIte]
      exact mem_insertSplit.mpr (Or.inl rfl)
    · by_cases h : j = i₀
      · simp only [P, h, ↓reduceIte]
        exact isCompatibleWith_of_mem (mem_insertSplit.mpr (Or.inl rfl))
      · simp only [P, h, ↓reduceIte]
        intro B hB
        simp [star] at hB
  have hnot : {a, b} ∉ (looseConsensus P').1 := by
    intro hmem'
    have hbcP : {b, c} ∈ (P' i₁).1 := by
      simp only [P', Ne.symm hi, ↓reduceIte]
      exact mem_insertSplit.mpr (Or.inl rfl)
    have hc := (mem_looseConsensus.mp hmem').2 i₁ _ hbcP
    rcases hc with h | h | h | h
    · exact disjoint_left.mp h (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_self b {c})
    · exact disjoint_left.mp h (mem_insert_self a {b})
        (show a ∈ ({b, c} : Finset α)ᶜ by simp [hab, hac])
    · exact disjoint_left.mp h (show c ∈ ({a, b} : Finset α)ᶜ by simp [hac.symm, hbc.symm])
        (mem_insert_of_mem (mem_singleton_self c))
    · exact disjoint_left.mp h (show d ∈ ({a, b} : Finset α)ᶜ by simp [hda, hdb])
        (show d ∈ ({b, c} : Finset α)ᶜ by simp [hdb, hdc])
  exact hnot (hmono hle hmem)

/-- **Loose consensus of unrooted trees is monotone on totally ordered refinements.** For a finite
set of taxa $\alpha$ and profiles $(T_i)_{i \in \iota}$ and $(T'_i)_{i \in \iota}$ of unrooted
phylogenetic trees on $\alpha$ (each represented by its nontrivial splits) indexed by a nonempty
finite set $\iota$, if $T'_i$ refines $T_i$ for every $i$ (every split of $T_i$ is a split of
$T'_i$) and any two trees $T'_i$, $T'_j$ are comparable (one refines the other), then the loose
consensus tree of $(T'_i)_i$ refines that of $(T_i)_i$; the loose consensus tree has as splits the
splits of some tree of the profile that are compatible with every split of every tree of the
profile.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.3, pp. 7–8)][fischer2025monotonicity]. -/
theorem looseConsensus_le_looseConsensus {P P' : ι → UnrootedTree α} (h : P ≤ P')
    (hlin : ∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) : looseConsensus P ≤ looseConsensus P' := by
  obtain ⟨m, -, hm⟩ := exists_max_image (univ : Finset ι) (fun i => (P' i).1.card) univ_nonempty
  have hmax : ∀ i, P' i ≤ P' m := by
    intro i
    rcases hlin i m with him | hmi
    · exact him
    · exact (Subtype.ext (eq_of_subset_of_card_le hmi (hm i (mem_univ i)))).ge
  intro A hA
  obtain ⟨⟨i, hi⟩, -⟩ := mem_looseConsensus.mp hA
  have hAm : A ∈ (P' m).1 := hmax i (h i hi)
  exact mem_looseConsensus.mpr ⟨⟨m, hAm⟩, fun j B hB => (P' m).2.2.2 A hAm B (hmax j hB)⟩

/-- **Monotonic, unanimous consensus methods for unrooted trees refine strict consensus.** For a
finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$ of unrooted phylogenetic
trees on $\alpha$ (each represented by its nontrivial splits), indexed by a nonempty finite set
$\iota$, to trees. If $\phi$ is monotonic ($T'_i$ refining $T_i$ for every $i$ implies that
$\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every split of $T$ is a split
of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$), then $\phi((T_i)_i)$
refines the strict consensus tree of $(T_i)_i$, whose splits are the splits of every $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.9, p. 14)][fischer2025monotonicity]. -/
theorem strictConsensus_le {φ : (ι → UnrootedTree α) → UnrootedTree α} (hmono : Monotone φ)
    (hu : IsUnanimous φ) (P : ι → UnrootedTree α) : strictConsensus P ≤ φ P := by
  have hle : (fun _ => strictConsensus P) ≤ P := fun i _ hA => mem_strictConsensus.mp hA i
  calc strictConsensus P = φ fun _ => strictConsensus P := (isUnanimous_iff.mp hu _).symm
    _ ≤ φ P := hmono hle

omit [Nonempty ι] in
/-- **Loose consensus refines monotonic, unanimous consensus methods on compatible profiles of
unrooted trees.** For a finite set of taxa $\alpha$, let $\phi$ map profiles
$(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each represented by its
nontrivial splits), indexed by a finite set $\iota$, to trees. Let $\phi$ be monotonic
($T'_i$ refining $T_i$ for every $i$ implies that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where
$T'$ refines $T$ when every split of $T$ is a split of $T'$) and unanimous (a profile of copies of
one tree $T$ is sent to $T$). If every split of every $T_i$ is compatible with every split of every
$T_j$, then the loose consensus tree of $(T_i)_i$, whose splits are the splits of some $T_i$
compatible with every split of every $T_j$, refines $\phi((T_i)_i)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.10, p. 15)][fischer2025monotonicity]. -/
theorem le_looseConsensus {φ : (ι → UnrootedTree α) → UnrootedTree α} (hmono : Monotone φ)
    (hu : IsUnanimous φ) (P : ι → UnrootedTree α)
    (hP : ∀ i j, ∀ A ∈ (P i).1, IsCompatibleWith A (P j)) : φ P ≤ looseConsensus P := by
  have hle : P ≤ fun _ => looseConsensus P :=
    fun i A hA => mem_looseConsensus.mpr ⟨⟨i, hA⟩, fun j => hP i j A hA⟩
  calc φ P ≤ φ fun _ => looseConsensus P := hmono hle
    _ = looseConsensus P := isUnanimous_iff.mp hu _

omit [Nonempty ι] in
/-- **Splits of a monotonic, unanimous consensus tree are compatible with loose consensus, for
unrooted trees.** For a finite set of taxa $\alpha$, let $\phi$ map profiles $(T_i)_{i \in \iota}$
of unrooted phylogenetic trees on $\alpha$ (each represented by its nontrivial splits), indexed by
a finite set $\iota$, to trees, and let $\phi$ be monotonic ($T'_i$ refining $T_i$ for every $i$
implies that $\phi((T'_i)_i)$ refines $\phi((T_i)_i)$, where $T'$ refines $T$ when every split of
$T$ is a split of $T'$) and unanimous (a profile of copies of one tree $T$ is sent to $T$). Then
every split of $\phi((T_i)_i)$ is compatible with every split of the loose consensus
tree of $(T_i)_i$, whose splits are the splits of some $T_i$ compatible with every split of every
$T_j$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Corollary 3.15, p. 16)][fischer2025monotonicity], which
states it for regular consensus methods (unanimous, anonymous and neutral); the statement for
monotonic, unanimous methods is derived here. -/
theorem compatible_of_mem_looseConsensus {φ : (ι → UnrootedTree α) → UnrootedTree α}
    (hmono : Monotone φ) (hu : IsUnanimous φ) (P : ι → UnrootedTree α) {A B : Finset α}
    (hA : A ∈ (φ P).1) (hB : B ∈ (looseConsensus P).1) : Compatible A B := by
  by_contra h
  exact notMem_of_isCompatibleWith hmono hu P (mem_looseConsensus.mp hB).2
    (fun h' => h h'.symm) hA

end Consensus

/-! ### Infinitely many regular, monotonic, non-contradictory consensus methods -/

section Infinite

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Infinitely many regular, monotonic, non-contradictory consensus methods for unrooted
trees.** Let $\alpha$ be a finite set of at least four taxa. Consider consensus methods $\Phi$
defined for profiles of every size: for each $k \ge 1$, $\Phi_k$ maps profiles
$(T_1, \dots, T_k)$ of unrooted phylogenetic trees on $\alpha$ (each represented by its nontrivial
splits) to trees. There are infinitely many such $\Phi$ for which every $\Phi_k$ is regular
(unanimous, anonymous and neutral), monotonic (refining every tree of a profile refines the
consensus tree) and non-contradictory (every split of the consensus tree is compatible with every
split of some tree of the profile), and which differ from strict consensus (whose splits are the
splits of every tree) and from majority-rule consensus $\mathrm{MR}_p$ (whose splits are the
nontrivial splits of at least $p\%$ of the trees) for every real number $p > 50$. The bound on
$\alpha$ is needed: on fewer than four taxa the star tree is the only unrooted tree.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.18, p. 17)][fischer2025monotonicity], which
states it for consensus methods defined for every set of taxa and every profile size; the
statement for one set of taxa, with methods defined for every profile size, is derived here. -/
theorem infinite_isRegular_monotone_isNonContradictory (hα : 4 ≤ Fintype.card α) :
    {Φ : ∀ k : ℕ, (Fin (k + 1) → UnrootedTree α) → UnrootedTree α |
      (∀ k, IsRegular (Φ k) ∧ Monotone (Φ k) ∧ IsNonContradictory (Φ k)) ∧
        Φ ≠ (fun _ => strictConsensus) ∧
        ∀ (p : ℝ) (hp : 50 < p), Φ ≠ fun _ => majorityRule p hp}.Infinite := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card α)
  obtain ⟨d, -, hd⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({a, b, c} : Finset α)) (t := univ)
    (lt_of_le_of_lt card_le_three (by rw [card_univ]; omega))
  simp only [mem_insert, mem_singleton, not_or] at hd
  obtain ⟨hda, hdb, hdc⟩ := hd
  have hsz : 2 ≤ ({a, b} : Finset α).card ∧ 2 ≤ ({a, b} : Finset α)ᶜ.card := by
    refine ⟨(card_pair hab).ge, ?_⟩
    calc 2 = ({c, d} : Finset α).card := (card_pair fun h => hdc h.symm).symm
      _ ≤ _ := card_le_card fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [*, Ne.symm hac, Ne.symm hbc]
  let T₁ := insertSplit star {a, b} hsz (fun B hB => by simp [star] at hB)
  let T₀ : UnrootedTree α := star
  have h₁ : ({a, b} : Finset α) ∈ T₁.1 := mem_insertSplit.mpr (Or.inl rfl)
  have h₀ : ({a, b} : Finset α) ∉ T₀.1 := by simp [T₀, star]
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
  let Φ (m : ℕ) : ∀ k : ℕ, (Fin (k + 1) → UnrootedTree α) → UnrootedTree α :=
    fun k => majorityRule (pct m k) (hpct1 m k)
  -- Profiles of `s` trees whose first `r` trees are `T₁` and whose others are `T₀`.
  let prof (s r : ℕ) : Fin s → UnrootedTree α := fun i => if (i : ℕ) < r then T₁ else T₀
  have hcount (s r : ℕ) (hr : r ≤ s) :
      (univ.filter fun i : Fin s => ({a, b} : Finset α) ∈ (prof s r i).1).card = r := by
    have hf : (univ.filter fun i : Fin s => ({a, b} : Finset α) ∈ (prof s r i).1) =
        univ.filter fun i : Fin s => (i : ℕ) < r := by
      refine filter_congr fun i _ => ?_
      by_cases hi : (i : ℕ) < r
      · simp only [prof, hi, ↓reduceIte, h₁]
      · simp only [prof, hi, ↓reduceIte, h₀]
    rw [hf, Fin.card_filter_val_lt, min_eq_right hr]
  have key (m k r : ℕ) (hr : r ≤ k + 1) :
      ({a, b} : Finset α) ∈ (Φ m k (prof (k + 1) r)).1 ↔ thr m k ≤ r := by
    change ({a, b} : Finset α) ∈ (majorityRule (pct m k) _ (prof (k + 1) r)).1 ↔ _
    rw [mem_majorityRule, hcount _ _ hr, Fintype.card_fin]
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
  · refine ⟨fun k => ⟨isRegular_consensus.2 _ _ (hpct2 m k), monotone_majorityRule _ _,
      isNonContradictory_consensus.2.1 _ _⟩, fun hΦ => ?_, fun p hp hΦ => ?_⟩
    · have h := (key m (2 * m + 2) (m + 2) (by omega)).mpr (hthr_eq m).le
      rw [congrFun hΦ (2 * m + 2), mem_strictConsensus] at h
      have h' := h ⟨m + 2, by omega⟩
      simp only [prof, lt_irrefl, ↓reduceIte] at h'
      exact h₀ h'
    · have h1 := (key m (2 * m + 2) (m + 2) (by omega)).mpr (hthr_eq m).le
      rw [congrFun hΦ (2 * m + 2), mem_majorityRule, hcount _ _ (by omega), Fintype.card_fin] at h1
      have h2 : ({a, b} : Finset α) ∉ (Φ m (4 * m + 5) (prof (4 * m + 6) (4 * m + 5))).1 := by
        rw [key m (4 * m + 5) (4 * m + 5) (by omega)]
        simp only [thr]
        split_ifs with h' <;> omega
      rw [congrFun hΦ (4 * m + 5), mem_majorityRule, hcount _ _ (by omega), Fintype.card_fin] at h2
      push_cast at h1 h2
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith

end Infinite

/-! ### Matrix representation with compatibility -/

section MRC

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The binary characters of a profile.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each represented by its
nontrivial splits) indexed by a finite set $\iota$, the characters of the profile are the pairs
$(i, A)$ where $A$ is a side of a nontrivial split of $T_i$; a nontrivial split of $T_i$ gives the
two pairs $(i, A)$ and $(i, \alpha \setminus A)$, and a split shared by several trees is counted
once for each of them, as two pairs.

Source: introduced here, for the multiset $\mathcal B(\mathcal P)$ of the nontrivial binary
characters of the trees of a profile in [M. Fischer and M. Hendriksen, *A survey of the
monotonicity and non-contradiction of consensus methods and supertree methods* (§2.1, p. 3, and
§2.3, p. 6)][fischer2025monotonicity], where a character is the split it codes, kept once for each
tree. -/
def characters (P : ι → UnrootedTree α) : Finset (ι × Finset α) :=
  univ.filter fun c => c.2 ∈ (P c.1).1

omit [DecidableEq ι] in
-- `characters`, unfolded.
theorem mem_characters {P : ι → UnrootedTree α} {c : ι × Finset α} :
    c ∈ characters P ↔ c.2 ∈ (P c.1).1 := by
  simp [characters]

/-- **Compatible sets of characters.** For a finite set of taxa $\alpha$ and a set $\iota$, a set
$K$ of pairs $(i, A)$, with $i \in \iota$ and $A \subseteq \alpha$, is a compatible set of
characters when it contains $(i, \alpha \setminus A)$ with each of its members $(i, A)$ and any two
of its members $(i, A)$, $(j, B)$ have compatible splits: one of $A \cap B$, $A \setminus B$,
$B \setminus A$, $\alpha \setminus (A \cup B)$ is empty.

Source: introduced here, for the compatible sets of binary characters of [M. Fischer and M.
Hendriksen, *A survey of the monotonicity and non-contradiction of consensus methods and supertree
methods* (§2.3, pp. 6–7)][fischer2025monotonicity], where a set of characters is compatible when
any two of its characters code compatible splits. -/
def IsCompatibleCharacterSet (K : Finset (ι × Finset α)) : Prop :=
  (∀ c ∈ K, (c.1, c.2ᶜ) ∈ K) ∧ ∀ c ∈ K, ∀ d ∈ K, Compatible c.2 d.2

omit [Fintype ι] [DecidableEq ι] in
-- `IsCompatibleCharacterSet`, unfolded.
theorem isCompatibleCharacterSet_iff {K : Finset (ι × Finset α)} :
    IsCompatibleCharacterSet K ↔
      (∀ c ∈ K, (c.1, c.2ᶜ) ∈ K) ∧ ∀ c ∈ K, ∀ d ∈ K, Compatible c.2 d.2 :=
  Iff.rfl

/-- **Matrix representation with compatibility (MRC) trees.** For a finite set of taxa $\alpha$
and a profile $\mathcal P = (T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits) indexed by a finite set $\iota$, a tree $T$ is an MRC tree of
$\mathcal P$ when there is a compatible set $K$ of characters of $\mathcal P$ (pairs $(i, A)$ with
$A$ a side of a nontrivial split of $T_i$, closed under $(i, A) \mapsto (i, \alpha \setminus A)$,
any two with compatible splits) of the largest size among such sets, whose sides are exactly the
sides of the splits of $T$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (§2.3, pp. 6–7)][fischer2025monotonicity], which defines
an MRC tree as the tree induced by a maximum compatible subset of the multiset of nontrivial binary
characters of the input trees, and uses MRC as a consensus method on profiles with a unique MRC
tree. -/
def IsMRCTree (P : ι → UnrootedTree α) (T : UnrootedTree α) : Prop :=
  ∃ K ⊆ characters P, IsCompatibleCharacterSet K ∧
    (∀ K' ⊆ characters P, IsCompatibleCharacterSet K' → K'.card ≤ K.card) ∧
    T.1 = K.image Prod.snd

omit [DecidableEq ι] in
-- `IsMRCTree`, unfolded.
theorem isMRCTree_iff {P : ι → UnrootedTree α} {T : UnrootedTree α} :
    IsMRCTree P T ↔ ∃ K ⊆ characters P, IsCompatibleCharacterSet K ∧
      (∀ K' ⊆ characters P, IsCompatibleCharacterSet K' → K'.card ≤ K.card) ∧
      T.1 = K.image Prod.snd :=
  Iff.rfl

omit [DecidableEq ι] in
/-- **MRC is co-Pareto.** For a finite set of taxa $\alpha$ and a profile $(T_i)_{i \in \iota}$ of
unrooted phylogenetic trees on $\alpha$ (each represented by its nontrivial splits) indexed by a
finite set $\iota$, every split of an MRC tree of the profile (the tree of a largest compatible set
of characters of the profile) is a split of at least one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.8, p. 10)][fischer2025monotonicity]. -/
theorem IsMRCTree.exists_mem {P : ι → UnrootedTree α} {T : UnrootedTree α} (hT : IsMRCTree P T)
    {A : Finset α} (hA : A ∈ T.1) : ∃ i, A ∈ (P i).1 := by
  obtain ⟨K, hK, -, -, hTK⟩ := hT
  rw [hTK] at hA
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hA
  exact ⟨c.1, (mem_filter.mp (hK hc)).2⟩

omit [DecidableEq ι] in
/-- **MRC is non-contradictory.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each represented by its
nontrivial splits) indexed by a finite set $\iota$, every split of an MRC tree of the profile (the
tree of a largest compatible set of characters of the profile) is compatible with every split of
at least one $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.8, p. 10)][fischer2025monotonicity]. -/
theorem IsMRCTree.exists_isCompatibleWith {P : ι → UnrootedTree α} {T : UnrootedTree α}
    (hT : IsMRCTree P T) {A : Finset α} (hA : A ∈ T.1) : ∃ i, IsCompatibleWith A (P i) := by
  obtain ⟨i, hi⟩ := hT.exists_mem hA
  exact ⟨i, isCompatibleWith_of_mem hi⟩

omit [DecidableEq ι] in
-- A profile whose MRC trees are those of one compatible set of characters `K₀`, of the largest
-- size, has exactly one MRC tree.
private theorem isMRCTree_iff_eq {P : ι → UnrootedTree α} {K₀ : Finset (ι × Finset α)}
    (hK₀ : K₀ ⊆ characters P) (hc₀ : IsCompatibleCharacterSet K₀)
    (hbound : ∀ K ⊆ characters P, IsCompatibleCharacterSet K →
      K.card ≤ K₀.card ∧ (K.card = K₀.card → K = K₀))
    {T₀ : UnrootedTree α} (hT₀ : T₀.1 = K₀.image Prod.snd) (S : UnrootedTree α) :
    IsMRCTree P S ↔ S = T₀ := by
  constructor
  · rintro ⟨K, hK, hc, hmax, hSK⟩
    have h1 := hmax K₀ hK₀ hc₀
    have h2 := hbound K hK hc
    have hKK : K = K₀ := h2.2 (le_antisymm h2.1 h1)
    exact Subtype.ext (by rw [hSK, hT₀, hKK])
  · rintro rfl
    exact ⟨K₀, hK₀, hc₀, fun K hK hc => (hbound K hK hc).1, hT₀⟩

end MRC

/-- **MRC is not monotonic.** There are profiles $\mathcal P = (T_1, T_2, T_3)$ and
$\mathcal P' = (T'_1, T'_2, T'_3)$ of unrooted phylogenetic trees on four taxa (each represented
by its nontrivial splits), with $T'_i$ refining $T_i$ for every $i$ (every split of $T_i$ is a
split of $T'_i$), such that each profile has exactly one MRC tree (the tree of a largest compatible
set of characters of the profile) and the MRC tree of $\mathcal P'$ does not refine that of
$\mathcal P$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.5, p. 9)][fischer2025monotonicity]. -/
theorem not_monotone_mrc :
    ∃ P P' : Fin 3 → UnrootedTree (Fin 4), P ≤ P' ∧ ∃ T T' : UnrootedTree (Fin 4),
      (∀ S, IsMRCTree P S ↔ S = T) ∧ (∀ S, IsMRCTree P' S ↔ S = T') ∧ ¬ T ≤ T' := by
  let star4 : UnrootedTree (Fin 4) := ⟨∅, by simp [IsTreeSplits]⟩
  let T12 : UnrootedTree (Fin 4) := ⟨{{0, 1}, {2, 3}}, by unfold IsTreeSplits Compatible; decide⟩
  let T13 : UnrootedTree (Fin 4) := ⟨{{0, 2}, {1, 3}}, by unfold IsTreeSplits Compatible; decide⟩
  let P : Fin 3 → UnrootedTree (Fin 4) := ![star4, star4, T12]
  let P' : Fin 3 → UnrootedTree (Fin 4) := ![T13, T13, T12]
  have hcomp : ∀ K : Finset (Fin 3 × Finset (Fin 4)), IsCompatibleCharacterSet K ↔
      ((∀ c ∈ K, (c.1, c.2ᶜ) ∈ K) ∧ ∀ c ∈ K, ∀ d ∈ K,
        c.2 ∩ d.2 = ∅ ∨ c.2 ∩ d.2ᶜ = ∅ ∨ c.2ᶜ ∩ d.2 = ∅ ∨ c.2ᶜ ∩ d.2ᶜ = ∅) := by
    intro K
    simp only [IsCompatibleCharacterSet, Compatible, disjoint_iff_inter_eq_empty]
  have hchar : characters P = {(2, {0, 1}), (2, {2, 3})} := by decide
  have hchar' : characters P' = {(0, {0, 2}), (0, {1, 3}), (1, {0, 2}), (1, {1, 3}),
      (2, {0, 1}), (2, {2, 3})} := by decide
  refine ⟨P, P', by decide, T12, T13, isMRCTree_iff_eq (K₀ := {(2, {0, 1}), (2, {2, 3})})
    (by rw [hchar]) (by rw [hcomp]; exact ⟨by decide, by decide⟩) ?_ (by decide),
    isMRCTree_iff_eq (K₀ := {(0, {0, 2}), (0, {1, 3}), (1, {0, 2}), (1, {1, 3})})
    (by rw [hchar']; decide) (by rw [hcomp]; exact ⟨by decide, by decide⟩) ?_ (by decide),
    by decide⟩
  · intro K hK _
    rw [hchar] at hK
    exact ⟨card_le_card hK, fun h => eq_of_subset_of_card_le hK h.ge⟩
  · intro K hK hc
    rw [hchar'] at hK
    by_cases h2 : ∃ d ∈ K, d.1 = 2
    · obtain ⟨d, hd, hd2⟩ := h2
      have hsub : K ⊆ {(2, {0, 1}), (2, {2, 3})} := by
        intro c hc'
        have hcK := hK hc'
        have hdK := hK hd
        simp only [mem_insert, mem_singleton] at hcK hdK ⊢
        rcases hcK with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hdK with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd hd2 (by decide)
          | exact absurd (hc.2 _ hc' _ hd) (by unfold Compatible; decide)
          | simp
      have hcard : K.card ≤ 2 := (card_le_card hsub).trans (by decide)
      exact ⟨by rw [show ({(0, {0, 2}), (0, {1, 3}), (1, {0, 2}), (1, {1, 3})} :
          Finset (Fin 3 × Finset (Fin 4))).card = 4 by decide]; omega,
        fun h => absurd h (by rw [show ({(0, {0, 2}), (0, {1, 3}), (1, {0, 2}), (1, {1, 3})} :
          Finset (Fin 3 × Finset (Fin 4))).card = 4 by decide]; omega)⟩
    · push Not at h2
      have hsub : K ⊆ {(0, {0, 2}), (0, {1, 3}), (1, {0, 2}), (1, {1, 3})} := by
        intro c hc'
        have hcK := hK hc'
        have hc2 := h2 c hc'
        simp only [mem_insert, mem_singleton] at hcK ⊢
        rcases hcK with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      exact ⟨card_le_card hsub, fun h => eq_of_subset_of_card_le hsub h.ge⟩

end Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted
