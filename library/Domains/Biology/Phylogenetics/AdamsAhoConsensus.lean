/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
public import Domains.Biology.Phylogenetics.ConsensusMonotonicity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Disjoint

/-!
# Adams and Aho consensus

Adams and Aho consensus build a rooted tree by recursive partitioning: the set of all taxa is cut
into blocks, each block of at least two taxa is cut again, and the clusters of the consensus tree
are the blocks met on the way. Adams consensus puts two taxa of a set $Y$ in one block when, in
every input tree, some cluster containing both does not contain $Y$ (`adamsBlock`); the source
describes these blocks as the nonempty intersections of the maximal clusters other than $Y$ of the
trees. Aho consensus cuts $Y$ into the connected components of the graph on $Y$ joining two taxa
$x_1, x_2$ when the rooted triplet $x_1 x_2 \mid x_3$ is displayed by every input tree for some
$x_3 \in Y$ (`ahoEdge`, `ahoBlock`). Trees are rooted trees given by their clusters
(`Domains.Biology.Phylogenetics.ConsensusMonotonicity.Hierarchy`).

## Main results

* `adamsConsensus`, `ahoConsensus`: the two methods, for nonempty finite sets of taxa and profiles.
* `ahoTree_eq_some`: Aho consensus is the BUILD algorithm
  (`WantedExt.Biology.AhoTreeCharacterizationWanted.ahoTree`) applied to the rooted triplets
  displayed by every tree of the profile.
* `adamsConsensus_eq_of_le`, `ahoConsensus_eq_of_le`: on a profile with a tree that every tree of
  the profile refines, both return that tree.
* `adamsConsensus_le_of_chain`, `ahoConsensus_le_of_chain`: both are monotone between two profiles
  that are each totally ordered by refinement.
* `not_monotone_adamsConsensus`, `not_monotone_ahoConsensus`: neither method is monotonic on
  profiles of two trees on five taxa.
* `exists_not_le_adamsConsensus_of_chain`, `exists_not_le_ahoConsensus_of_chain`: on four taxa,
  monotonicity fails for two profiles of two trees of which only the refined one is totally
  ordered.
* `not_isNonContradictory_adamsConsensus`, `not_isNonContradictory_ahoConsensus`: neither method
  is non-contradictory on profiles of two trees on six taxa.

## References

* [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of consensus
  methods and supertree methods*][fischer2025monotonicity]
-/

public section

namespace Domains.Biology.Phylogenetics.AdamsAhoConsensus

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (DisplaysTriplet IsHierarchy)
open Domains.Biology.Phylogenetics.ConsensusMonotonicity
  (Hierarchy IsNonContradictory IsCompatibleWith isCompatibleWith_iff isNonContradictory_iff)

/-! ### Hierarchies from recursive partitions -/

section Recursive

variable {α : Type*} [DecidableEq α]

/-- **Clusters of a recursive partition.** For a set of taxa $\alpha$, a rule $\beta$ giving for a
finite set of taxa $Y$ and a taxon $x$ the block $\beta(Y, x)$ of $x$ in $Y$, a number $n$ of rounds
and a finite set $Y$, the clusters of the recursive partition of $Y$ are $Y$ together with, when
$Y$ has at least two taxa and $n \ge 1$, the clusters of the recursive partition in $n - 1$ rounds
of each block $\beta(Y, x)$ with $x \in Y$.

Source: introduced here, for the recursive partitioning that builds the Adams and Aho consensus
trees in [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (§2.2, p. 5)][fischer2025monotonicity]. -/
def recClusters (β : Finset α → α → Finset α) : ℕ → Finset α → Finset (Finset α)
  | 0, Y => {Y}
  | n + 1, Y =>
      if 2 ≤ Y.card then insert Y (Y.biUnion fun x => recClusters β n (β Y x)) else {Y}

-- `recClusters` in no round.
theorem recClusters_zero (β : Finset α → α → Finset α) (Y : Finset α) :
    recClusters β 0 Y = {Y} := by
  rw [recClusters]

-- `recClusters`, one more round.
theorem recClusters_succ (β : Finset α → α → Finset α) (n : ℕ) (Y : Finset α) :
    recClusters β (n + 1) Y =
      if 2 ≤ Y.card then insert Y (Y.biUnion fun x => recClusters β n (β Y x)) else {Y} := by
  rw [recClusters]

/-- **Rules that partition a set into proper blocks.** For a set of taxa $\alpha$, a rule $\beta$
giving for a finite set of taxa $Y$ and a taxon $x$ a finite set $\beta(Y, x)$ partitions sets into
proper blocks when, for every finite set $Y$ with at least two taxa and every $x \in Y$, the block
$\beta(Y, x)$ contains $x$, is contained in $Y$, is not $Y$, and equals $\beta(Y, y)$ for each of
its members $y$.

Source: introduced here, for the partitions $\Pi(X)$ of the Adams and Aho consensus constructions
in [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of consensus
methods and supertree methods* (§2.2, p. 5)][fischer2025monotonicity]. -/
structure IsProperPartition (β : Finset α → α → Finset α) : Prop where
  /-- Each taxon lies in its own block. -/
  mem : ∀ Y x, 2 ≤ Y.card → x ∈ Y → x ∈ β Y x
  /-- Blocks lie in the set being cut. -/
  subset : ∀ Y x, 2 ≤ Y.card → x ∈ Y → β Y x ⊆ Y
  /-- Blocks are proper. -/
  ne : ∀ Y x, 2 ≤ Y.card → x ∈ Y → β Y x ≠ Y
  /-- Blocks are classes. -/
  eq : ∀ Y x y, 2 ≤ Y.card → x ∈ Y → y ∈ β Y x → β Y y = β Y x

variable {β : Finset α → α → Finset α}

private theorem subset_of_mem_recClusters (hβ : IsProperPartition β) :
    ∀ n Y, ∀ C ∈ recClusters β n Y, C ⊆ Y := by
  intro n
  induction n with
  | zero => intro Y C hC; rw [recClusters, mem_singleton] at hC; exact hC ▸ subset_rfl
  | succ n ih =>
    intro Y C hC
    rw [recClusters] at hC
    split_ifs at hC with h
    · rcases mem_insert.mp hC with rfl | hC
      · exact subset_rfl
      · obtain ⟨x, hx, hC⟩ := mem_biUnion.mp hC
        exact (ih _ C hC).trans (hβ.subset Y x h hx)
    · rw [mem_singleton] at hC
      exact hC ▸ subset_rfl

private theorem nonempty_of_mem_recClusters (hβ : IsProperPartition β) :
    ∀ n Y, Y.Nonempty → ∀ C ∈ recClusters β n Y, C.Nonempty := by
  intro n
  induction n with
  | zero => intro Y hY C hC; rw [recClusters, mem_singleton] at hC; exact hC ▸ hY
  | succ n ih =>
    intro Y hY C hC
    rw [recClusters] at hC
    split_ifs at hC with h
    · rcases mem_insert.mp hC with rfl | hC
      · exact hY
      · obtain ⟨x, hx, hC⟩ := mem_biUnion.mp hC
        exact ih _ ⟨x, hβ.mem Y x h hx⟩ C hC
    · rw [mem_singleton] at hC
      exact hC ▸ hY

private theorem self_mem_recClusters (n : ℕ) (Y : Finset α) : Y ∈ recClusters β n Y := by
  cases n with
  | zero => exact mem_singleton_self Y
  | succ n =>
    rw [recClusters]
    split_ifs
    · exact mem_insert_self _ _
    · exact mem_singleton_self Y

private theorem singleton_mem_recClusters (hβ : IsProperPartition β) :
    ∀ n Y, Y.card ≤ n + 1 → ∀ y ∈ Y, {y} ∈ recClusters β n Y := by
  intro n
  induction n with
  | zero =>
    intro Y hY y hy
    rw [recClusters, mem_singleton]
    exact (eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz =>
      card_le_one.mp (by omega) z hz y hy⟩).symm
  | succ n ih =>
    intro Y hY y hy
    rw [recClusters]
    split_ifs with h
    · refine mem_insert_of_mem (mem_biUnion.mpr ⟨y, hy, ih _ ?_ y (hβ.mem Y y h hy)⟩)
      have hlt := card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hβ.subset Y y h hy, hβ.ne Y y h hy⟩)
      omega
    · rw [mem_singleton]
      exact (eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz =>
        card_le_one.mp (by omega) z hz y hy⟩).symm

private theorem laminar_recClusters (hβ : IsProperPartition β) :
    ∀ n Y, ∀ C ∈ recClusters β n Y, ∀ D ∈ recClusters β n Y, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  intro n
  induction n with
  | zero =>
    intro Y C hC D hD
    rw [recClusters, mem_singleton] at hC hD
    exact Or.inl (by rw [hC, hD])
  | succ n ih =>
    intro Y C hC D hD
    rw [recClusters] at hC hD
    split_ifs at hC hD with h
    · rcases mem_insert.mp hC with rfl | hC
      · exact Or.inr (Or.inl (subset_of_mem_recClusters hβ (n + 1) C D (by
          simp only [recClusters, h, ↓reduceIte]; exact hD)))
      rcases mem_insert.mp hD with rfl | hD
      · exact Or.inl (subset_of_mem_recClusters hβ (n + 1) D C (by
          simp only [recClusters, h, ↓reduceIte]; exact mem_insert_of_mem hC))
      obtain ⟨x, hx, hC⟩ := mem_biUnion.mp hC
      obtain ⟨x', hx', hD⟩ := mem_biUnion.mp hD
      by_cases hxx : β Y x = β Y x'
      · rw [hxx] at hC
        exact ih _ C hC D hD
      · refine Or.inr (Or.inr (disjoint_of_subset_left (subset_of_mem_recClusters hβ n _ C hC)
          (disjoint_of_subset_right (subset_of_mem_recClusters hβ n _ D hD) ?_)))
        refine disjoint_left.mpr fun z hz hz' => hxx ?_
        rw [← hβ.eq Y x z h hx hz, ← hβ.eq Y x' z h hx' hz']
    · rw [mem_singleton] at hC hD
      exact Or.inl (by rw [hC, hD])

/-- **The tree of a recursive partition.** For a nonempty finite set of taxa $\alpha$ and a rule
$\beta$ that partitions every set of at least two taxa into proper blocks ($\beta(Y, x)$ is the
block of $x$ in $Y$), the clusters of the recursive partition of $\alpha$ (the set $\alpha$, its
blocks, their blocks, and further blocks down to single taxa) form a rooted phylogenetic tree on
$\alpha$.

Source: introduced here, for the trees built from recursive partitions in [M. Fischer and M.
Hendriksen, *A survey of the monotonicity and non-contradiction of consensus methods and supertree
methods* (§2.2, p. 5)][fischer2025monotonicity]. -/
def recHierarchy [Fintype α] [Nonempty α] (β : Finset α → α → Finset α) (hβ : IsProperPartition β) :
    Hierarchy α :=
  ⟨recClusters β (Fintype.card α - 1) univ, by
    refine ⟨self_mem_recClusters _ _, fun C hC => ⟨nonempty_of_mem_recClusters hβ _ _
      univ_nonempty C hC, subset_univ C⟩, fun x _ => singleton_mem_recClusters hβ _ _
      (by rw [card_univ]; have := Fintype.card_pos (α := α); omega) x (mem_univ x),
      laminar_recClusters hβ _ _⟩⟩

-- The clusters of `recHierarchy`.
theorem recHierarchy_val [Fintype α] [Nonempty α] (β : Finset α → α → Finset α)
    (hβ : IsProperPartition β) :
    (recHierarchy β hβ).1 = recClusters β (Fintype.card α - 1) univ := by
  rw [recHierarchy]

end Recursive

/-! ### Adams and Aho blocks -/

section Blocks

variable {α : Type*} [Fintype α] {ι : Type*}

-- `x` and `y` lie in a common cluster of `H` that does not contain `Y`.
private def SameBlock (H : Hierarchy α) (Y : Finset α) (x y : α) : Prop :=
  ∃ C ∈ H.1, x ∈ C ∧ y ∈ C ∧ ¬ Y ⊆ C

private theorem nested_of_mem (H : Hierarchy α) {C D : Finset α} (hC : C ∈ H.1) (hD : D ∈ H.1)
    {x : α} (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C := by
  rcases H.2.2.2.2 C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxD (disjoint_left.mp h hxC)

private theorem SameBlock.trans {H : Hierarchy α} {Y : Finset α} {x y z : α}
    (h₁ : SameBlock H Y x y) (h₂ : SameBlock H Y y z) : SameBlock H Y x z := by
  obtain ⟨C, hC, hxC, hyC, hYC⟩ := h₁
  obtain ⟨D, hD, hyD, hzD, hYD⟩ := h₂
  rcases nested_of_mem H hC hD hyC hyD with h | h
  · exact ⟨D, hD, h hxC, hzD, hYD⟩
  · exact ⟨C, hC, hxC, h hzD, hYC⟩

private theorem SameBlock.symm {H : Hierarchy α} {Y : Finset α} {x y : α}
    (h : SameBlock H Y x y) : SameBlock H Y y x := by
  obtain ⟨C, hC, hxC, hyC, hYC⟩ := h
  exact ⟨C, hC, hyC, hxC, hYC⟩

omit [Fintype α] in
private theorem not_subset_singleton {Y : Finset α} (hY : 2 ≤ Y.card) (x : α) : ¬ Y ⊆ {x} :=
  fun h => by have := card_le_card h; rw [card_singleton] at this; omega

private theorem sameBlock_self (H : Hierarchy α) {Y : Finset α} (hY : 2 ≤ Y.card) (x : α) :
    SameBlock H Y x x :=
  ⟨{x}, H.2.2.2.1 x (mem_univ x), mem_singleton_self x, mem_singleton_self x,
    not_subset_singleton hY x⟩

-- The largest cluster of `H` containing `x` and not containing `Y` holds every taxon in the
-- same block as `x`, and misses some taxon of `Y`.
private theorem exists_maxBlock (H : Hierarchy α) {Y : Finset α} (hY : 2 ≤ Y.card) (x : α) :
    ∃ M ∈ H.1, x ∈ M ∧ ¬ Y ⊆ M ∧ ∀ C ∈ H.1, x ∈ C → ¬ Y ⊆ C → C ⊆ M := by
  classical
  obtain ⟨M, hM, hMmax⟩ := exists_max_image (H.1.filter fun C => x ∈ C ∧ ¬ Y ⊆ C) card
    ⟨{x}, mem_filter.mpr ⟨H.2.2.2.1 x (mem_univ x), mem_singleton_self x,
      not_subset_singleton hY x⟩⟩
  obtain ⟨hMH, hxM, hYM⟩ := mem_filter.mp hM
  refine ⟨M, hMH, hxM, hYM, fun C hC hxC hYC => ?_⟩
  rcases nested_of_mem H hC hMH hxC hxM with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h (hMmax C (mem_filter.mpr ⟨hC, hxC, hYC⟩))).symm ▸
      subset_rfl

private theorem exists_not_sameBlock (H : Hierarchy α) {Y : Finset α} (hY : 2 ≤ Y.card)
    (x : α) : ∃ z ∈ Y, ∀ y, SameBlock H Y x y → y ≠ z := by
  obtain ⟨M, -, -, hYM, hmax⟩ := exists_maxBlock H hY x
  obtain ⟨z, hzY, hzM⟩ := not_subset.mp hYM
  refine ⟨z, hzY, fun y ⟨C, hC, hxC, hyC, hYC⟩ hyz => hzM ?_⟩
  exact hmax C hC hxC hYC (hyz ▸ hyC)

variable [DecidableEq α] [Fintype ι]

/-- **Adams blocks.** For a finite set of taxa $\alpha$, a profile $(T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$ (each represented by its set of clusters) indexed by a finite set
$\iota$, a set of taxa $Y$ and a taxon $x$, the Adams block of $x$ in $Y$ is the set of taxa
$y \in Y$ such that, for every $i$, some cluster of $T_i$ contains $x$ and $y$ but does not contain
$Y$.

Source: introduced here, for the partition $\Pi(Y)$ of Adams consensus, the nonempty intersections
of the maximal clusters other than $Y$ of the trees, in [M. Fischer and M. Hendriksen, *A survey of
the monotonicity and non-contradiction of consensus methods and supertree methods* (§2.2, p. 5)
][fischer2025monotonicity]. -/
def adamsBlock (P : ι → Hierarchy α) (Y : Finset α) (x : α) : Finset α :=
  Y.filter fun y => ∀ i, ∃ C ∈ (P i).1, x ∈ C ∧ y ∈ C ∧ ¬ Y ⊆ C

-- `adamsBlock`, unfolded.
theorem mem_adamsBlock {P : ι → Hierarchy α} {Y : Finset α} {x y : α} :
    y ∈ adamsBlock P Y x ↔ y ∈ Y ∧ ∀ i, ∃ C ∈ (P i).1, x ∈ C ∧ y ∈ C ∧ ¬ Y ⊆ C := by
  simp [adamsBlock]

/-- **Aho edges.** For a finite set of taxa $\alpha$, a profile $(T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$ (each represented by its set of clusters) indexed by a set $\iota$
and a set of taxa $Y$, the Aho edge relation holds for taxa $u$ and $v$ when, for some $w \in Y$,
every tree $T_i$ displays the rooted triplet $u v \mid w$: some cluster of $T_i$ contains $u$ and
$v$ but not $w$. For distinct taxa $u, v$ of $Y$ it is the adjacency of the Aho graph on $Y$.

Source: introduced here, for the graph $(X, E)$ of Aho consensus in [M. Fischer and M. Hendriksen,
*A survey of the monotonicity and non-contradiction of consensus methods and supertree methods*
(§2.2, p. 5)][fischer2025monotonicity]. -/
abbrev ahoEdge (P : ι → Hierarchy α) (Y : Finset α) (u v : α) : Prop :=
  ∃ w ∈ Y, ∀ i, ∃ C ∈ (P i).1, u ∈ C ∧ v ∈ C ∧ w ∉ C

omit [DecidableEq α] [Fintype ι] in
-- `ahoEdge` through main's `DisplaysTriplet`.
theorem ahoEdge_iff_displaysTriplet {P : ι → Hierarchy α} {Y : Finset α} {u v : α} :
    ahoEdge P Y u v ↔ ∃ w ∈ Y, ∀ i, DisplaysTriplet (P i).1 ⟨u, v, w⟩ :=
  Iff.rfl

-- The taxa reached from `x` in `n` steps: `x` and the taxa `v` of `Y` with an Aho edge from a
-- taxon reached in fewer steps.
private def ahoReach (P : ι → Hierarchy α) (Y : Finset α) : ℕ → α → Finset α
  | 0, x => {x}
  | n + 1, x => ahoReach P Y n x ∪ Y.filter fun v => ∃ u ∈ ahoReach P Y n x, ahoEdge P Y u v

/-- **Aho blocks.** For a finite set of taxa $\alpha$, a profile $(T_i)_{i \in \iota}$ of rooted
phylogenetic trees on $\alpha$ (each represented by its set of clusters) indexed by a finite set
$\iota$, a set of taxa $Y$ and a taxon $x \in Y$, the Aho block of $x$ in $Y$ is the connected
component of $x$ in the graph on $Y$ that joins distinct taxa $u$ and $v$ when, for some $w \in Y$,
every tree displays the rooted triplet $u v \mid w$.

Source: introduced here, for the partition $\Pi(Y)$ of Aho consensus, the connected components of
the graph $(Y, E)$, in [M. Fischer and M. Hendriksen, *A survey of the monotonicity and
non-contradiction of consensus methods and supertree methods* (§2.2, p. 5)
][fischer2025monotonicity]. -/
def ahoBlock (P : ι → Hierarchy α) (Y : Finset α) (x : α) : Finset α :=
  ahoReach P Y Y.card x

-- Two taxa of `Y` joined in the Aho graph on `Y`.
private def AhoRel (P : ι → Hierarchy α) (Y : Finset α) (u v : α) : Prop :=
  u ∈ Y ∧ v ∈ Y ∧ ahoEdge P Y u v

omit [DecidableEq α] [Fintype ι] in
private theorem ahoRel_symm {P : ι → Hierarchy α} {Y : Finset α} {u v : α}
    (h : AhoRel P Y u v) : AhoRel P Y v u := by
  obtain ⟨hu, hv, w, hw, h⟩ := h
  exact ⟨hv, hu, w, hw, fun i => by
    obtain ⟨C, hC, huC, hvC, hwC⟩ := h i
    exact ⟨C, hC, hvC, huC, hwC⟩⟩

omit [DecidableEq α] [Fintype ι] in
private instance instSymmAhoRel {P : ι → Hierarchy α} {Y : Finset α} : Std.Symm (AhoRel P Y) :=
  ⟨fun _ _ => ahoRel_symm⟩

private theorem ahoReach_subset (P : ι → Hierarchy α) {Y : Finset α} {x : α} (hx : x ∈ Y) :
    ∀ n, ahoReach P Y n x ⊆ Y := by
  intro n
  induction n with
  | zero => exact singleton_subset_iff.mpr hx
  | succ n ih => exact union_subset ih (filter_subset _ _)

private theorem mem_ahoReach_self (P : ι → Hierarchy α) (Y : Finset α) (x : α) :
    ∀ n, x ∈ ahoReach P Y n x := by
  intro n
  induction n with
  | zero => exact mem_singleton_self x
  | succ n ih => exact mem_union_left _ ih

private theorem relation_of_mem_ahoReach (P : ι → Hierarchy α) {Y : Finset α} {x : α}
    (hx : x ∈ Y) : ∀ n, ∀ v ∈ ahoReach P Y n x, Relation.ReflTransGen (AhoRel P Y) x v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [ahoReach, mem_singleton] at hv
    exact hv ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact ih v hv
    · obtain ⟨hvY, u, hu, he⟩ := mem_filter.mp hv
      exact (ih u hu).tail ⟨ahoReach_subset P hx n hu, hvY, he⟩

private theorem ahoReach_succ (P : ι → Hierarchy α) (Y : Finset α) (x : α) (n : ℕ) :
    ahoReach P Y (n + 1) x =
      ahoReach P Y n x ∪ Y.filter fun v => ∃ u ∈ ahoReach P Y n x, ahoEdge P Y u v := rfl

private theorem mem_ahoReach_of_relation (P : ι → Hierarchy α) {Y : Finset α} {x : α}
    (hx : x ∈ Y) {v : α} (h : Relation.ReflTransGen (AhoRel P Y) x v) :
    v ∈ ahoReach P Y Y.card x := by
  classical
  -- The reached sets grow until they stop growing, which happens within `|Y|` steps.
  have grow : ∀ n, n + 1 ≤ (ahoReach P Y n x).card ∨
      ∃ k ≤ n, ahoReach P Y (k + 1) x = ahoReach P Y k x := by
    intro n
    induction n with
    | zero => exact Or.inl (by simp [ahoReach])
    | succ n ih =>
      rcases ih with ih | ih
      · by_cases hst : ahoReach P Y (n + 1) x = ahoReach P Y n x
        · exact Or.inr ⟨n, Nat.le_succ n, hst⟩
        · left
          have hss : ahoReach P Y n x ⊂ ahoReach P Y (n + 1) x :=
            Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm hst⟩
          have := card_lt_card hss
          omega
      · obtain ⟨k, hk, hst⟩ := ih
        exact Or.inr ⟨k, hk.trans (Nat.le_succ n), hst⟩
  obtain ⟨k, hk, hst⟩ : ∃ k ≤ Y.card, ahoReach P Y (k + 1) x = ahoReach P Y k x := by
    rcases grow Y.card with h | h
    · have := card_le_card (ahoReach_subset P hx Y.card)
      omega
    · exact h
  have hconst : ∀ m, ahoReach P Y (k + m) x = ahoReach P Y k x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, ahoReach_succ, ih, ← ahoReach_succ, hst]
  have hY : ahoReach P Y Y.card x = ahoReach P Y k x := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, hconst]
  rw [hY]
  induction h with
  | refl => exact mem_ahoReach_self P Y x k
  | tail _ hrel ih =>
    obtain ⟨-, hvY, he⟩ := hrel
    rw [← hst, ahoReach_succ]
    exact mem_union_right _ (mem_filter.mpr ⟨hvY, _, ih, he⟩)

private theorem mem_ahoBlock_aux (P : ι → Hierarchy α) {Y : Finset α} {x : α} (hx : x ∈ Y)
    {v : α} : v ∈ ahoBlock P Y x ↔ Relation.ReflTransGen (AhoRel P Y) x v :=
  ⟨relation_of_mem_ahoReach P hx _ v, mem_ahoReach_of_relation P hx⟩

-- `ahoBlock`, unfolded.
theorem mem_ahoBlock (P : ι → Hierarchy α) {Y : Finset α} {x : α} (hx : x ∈ Y) {v : α} :
    v ∈ ahoBlock P Y x ↔
      Relation.ReflTransGen (fun u w => u ∈ Y ∧ w ∈ Y ∧ ahoEdge P Y u w) x v :=
  mem_ahoBlock_aux P hx

omit [DecidableEq α] [Fintype ι] in
private theorem sameBlock_of_relation (P : ι → Hierarchy α) {Y : Finset α} (hY : 2 ≤ Y.card)
    (i : ι) {x v : α} (h : Relation.ReflTransGen (AhoRel P Y) x v) : SameBlock (P i) Y x v := by
  induction h with
  | refl => exact sameBlock_self (P i) hY x
  | tail _ hrel ih =>
    obtain ⟨-, -, w, hw, hall⟩ := hrel
    obtain ⟨C, hC, huC, hvC, hwC⟩ := hall i
    exact ih.trans ⟨C, hC, huC, hvC, fun h => hwC (h hw)⟩

variable [Nonempty ι]

/-- **Adams blocks are proper classes.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, for every set $Y$ of at least two taxa and every
$x \in Y$, the Adams block of $x$ in $Y$ (the taxa $y \in Y$ such that, for every $i$, some cluster
of $T_i$ contains $x$ and $y$ but does not contain $Y$) contains $x$, lies in $Y$, is not $Y$, and
is the Adams block of each of its members.

Source: derived here, for the partition $\Pi(Y)$ of Adams consensus in [M. Fischer and M.
Hendriksen, *A survey of the monotonicity and non-contradiction of consensus methods and supertree
methods* (§2.2, p. 5)][fischer2025monotonicity]. -/
theorem isProperPartition_adamsBlock (P : ι → Hierarchy α) :
    IsProperPartition (adamsBlock P) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun Y x hY hx => mem_filter.mpr ⟨hx, fun i => sameBlock_self (P i) hY x⟩,
    fun Y x _ _ => filter_subset _ _, fun Y x hY hx h => ?_, fun Y x y hY hx hy => ?_⟩
  · obtain ⟨z, hzY, hz⟩ := exists_not_sameBlock (P i₀) hY x
    rw [← h] at hzY
    exact hz z ((mem_filter.mp hzY).2 i₀) rfl
  · have hxy := (mem_filter.mp hy).2
    ext z
    simp only [adamsBlock, mem_filter]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, fun i => SameBlock.trans (hxy i) (h i)⟩,
      fun ⟨hz, h⟩ => ⟨hz, fun i => SameBlock.trans (SameBlock.symm (hxy i)) (h i)⟩⟩

/-- **Aho blocks are proper classes.** For a finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, for every set $Y$ of at least two taxa and every
$x \in Y$, the Aho block of $x$ in $Y$ (the connected component of $x$ in the graph on $Y$ that
joins $u$ and $v$ when, for some $w \in Y$, every tree displays the rooted triplet $u v \mid w$)
contains $x$, lies in $Y$, is not $Y$, and is the Aho block of each of its members.

Source: derived here, for the partition $\Pi(Y)$ of Aho consensus in [M. Fischer and M.
Hendriksen, *A survey of the monotonicity and non-contradiction of consensus methods and supertree
methods* (§2.2, p. 5)][fischer2025monotonicity]. -/
theorem isProperPartition_ahoBlock (P : ι → Hierarchy α) : IsProperPartition (ahoBlock P) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun Y x _ _ => mem_ahoReach_self P Y x _, fun Y x _ hx => ahoReach_subset P hx _,
    fun Y x hY hx h => ?_, fun Y x y hY hx hy => ?_⟩
  · obtain ⟨z, hzY, hz⟩ := exists_not_sameBlock (P i₀) hY x
    rw [← h, mem_ahoBlock_aux P hx] at hzY
    exact hz z (sameBlock_of_relation P hY i₀ hzY) rfl
  · have hyY : y ∈ Y := ahoReach_subset P hx _ hy
    have hxy := (mem_ahoBlock_aux P hx).mp hy
    ext z
    rw [mem_ahoBlock_aux P hyY, mem_ahoBlock_aux P hx]
    exact ⟨fun h => hxy.trans h,
      fun h => (Std.Symm.symm _ _ hxy).trans h⟩

end Blocks

/-! ### Adams and Aho consensus -/

section Consensus

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {ι : Type*} [Fintype ι]
  [Nonempty ι]

/-- **Adams consensus.** For a nonempty finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, the Adams consensus tree has as clusters the
blocks of the recursive partition of $\alpha$ in which a set $Y$ of at least two taxa is cut into
its Adams blocks: two taxa of $Y$ lie in one block when, for every $i$, some cluster of $T_i$
contains both but does not contain $Y$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (§2.2, p. 5)][fischer2025monotonicity], which describes
the blocks of $Y$ as the nonempty intersections of the maximal clusters other than $Y$ of the
trees and bases its description on Bryant, Francis and Steel. -/
def adamsConsensus (P : ι → Hierarchy α) : Hierarchy α :=
  recHierarchy (adamsBlock P) (isProperPartition_adamsBlock P)

-- `adamsConsensus`, unfolded.
theorem adamsConsensus_def (P : ι → Hierarchy α) :
    adamsConsensus P = recHierarchy (adamsBlock P) (isProperPartition_adamsBlock P) := by
  rw [adamsConsensus]

/-- **Aho consensus.** For a nonempty finite set of taxa $\alpha$ and a profile
$(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by its set of
clusters) indexed by a nonempty finite set $\iota$, the Aho consensus tree has as clusters the
blocks of the recursive partition of $\alpha$ in which a set $Y$ of at least two taxa is cut into
the connected components of the graph on $Y$ that joins $x_1$ and $x_2$ when, for some $x_3 \in Y$,
every tree $T_i$ displays the rooted triplet $x_1 x_2 \mid x_3$ (some cluster of $T_i$ contains
$x_1$ and $x_2$ but not $x_3$).

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (§2.2, p. 5)][fischer2025monotonicity], which bases its
description on Bryant, Francis and Steel. -/
def ahoConsensus (P : ι → Hierarchy α) : Hierarchy α :=
  recHierarchy (ahoBlock P) (isProperPartition_ahoBlock P)

-- `ahoConsensus`, unfolded.
theorem ahoConsensus_def (P : ι → Hierarchy α) :
    ahoConsensus P = recHierarchy (ahoBlock P) (isProperPartition_ahoBlock P) := by
  rw [ahoConsensus]

end Consensus

/-! ### Aho consensus and BUILD -/

section Build

open WantedExt.Biology.AhoTreeCharacterizationWanted (ahoGraph ahoComponents build ahoTree)

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [Nonempty ι]

-- Reachability in main's Aho graph of the common triplets is the relation of the Aho blocks.
omit [Fintype ι] [Nonempty ι] in
private theorem reachable_iff (P : ι → Hierarchy α) (C : Finset α) {x y : α} :
    (ahoGraph {t | ∀ i, DisplaysTriplet (P i).1 t} C).Reachable x y ↔
      Relation.ReflTransGen (AhoRel P C) x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      simp only [ahoGraph, SimpleGraph.fromRel_adj, insert_subset_iff, singleton_subset_iff,
        and_assoc] at hadj
      obtain ⟨-, h | h⟩ := hadj
      · obtain ⟨hb, hc, t, ht, rfl, rfl, hz⟩ := h
        exact ih.tail ⟨hb, hc, t.z, hz, ht⟩
      · obtain ⟨hc, hb, t, ht, rfl, rfl, hz⟩ := h
        exact ih.tail (ahoRel_symm ⟨hc, hb, t.z, hz, ht⟩)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hrel ih =>
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · obtain ⟨hb, hc, w, hw, hall⟩ := hrel
        exact ih.tail ((SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨hbc, Or.inl ⟨insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩, ⟨b, c, w⟩, hall,
            rfl, rfl, hw⟩⟩)

omit [Nonempty ι] in
private theorem ahoComponents_eq (P : ι → Hierarchy α) (C : Finset α) :
    ahoComponents {t | ∀ i, DisplaysTriplet (P i).1 t} C = C.image (ahoBlock P C) := by
  classical
  unfold ahoComponents
  refine image_congr fun x hx => ?_
  ext y
  rw [mem_filter, mem_ahoBlock_aux P hx, reachable_iff P C]
  exact ⟨fun h => h.2, fun h => ⟨ahoReach_subset P hx _ (mem_ahoReach_of_relation P hx h), h⟩⟩

omit [Fintype α] in
private theorem recClusters_of_card_le_one {β : Finset α → α → Finset α} (n : ℕ) {C : Finset α}
    (hC : C.card ≤ 1) : recClusters β n C = {C} := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [recClusters, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private theorem build_eq (P : ι → Hierarchy α) :
    ∀ n, ∀ C : Finset α, C.Nonempty → C.card ≤ n + 1 →
      build (n + 1) {t | ∀ i, DisplaysTriplet (P i).1 t} C =
        some (recClusters (ahoBlock P) n C) := by
  classical
  have hβ := isProperPartition_ahoBlock P
  intro n
  induction n with
  | zero =>
    intro C hC hcard
    have h1 : C.card = 1 := le_antisymm hcard (card_pos.mpr hC)
    simp [build, hC, h1, recClusters]
  | succ m ih =>
    intro C hC hcard
    by_cases h1 : C.card = 1
    · rw [recClusters_of_card_le_one _ h1.le]
      simp [build, hC, h1]
    have h2 : 2 ≤ C.card := by have := card_pos.mpr hC; omega
    have hblock : ∀ x ∈ C, build (m + 1) {t | ∀ i, DisplaysTriplet (P i).1 t} (ahoBlock P C x) =
        some (recClusters (ahoBlock P) m (ahoBlock P C x)) := by
      intro x hx
      refine ih _ ⟨x, hβ.mem C x h2 hx⟩ ?_
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hβ.subset C x h2 hx, hβ.ne C x h2 hx⟩)
      omega
    have hparts : 1 < (C.image (ahoBlock P C)).card := by
      obtain ⟨x, hx⟩ := hC
      obtain ⟨z, hzC, hzx⟩ : ∃ z ∈ C, z ∉ ahoBlock P C x := by
        by_contra h
        push Not at h
        exact hβ.ne C x h2 hx (le_antisymm (hβ.subset C x h2 hx) h)
      refine one_lt_card.mpr ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hzC, fun he => ?_⟩
      exact hzx (he ▸ hβ.mem C z h2 hzC)
    have hsome : ∀ D ∈ C.image (ahoBlock P C),
        (build (m + 1) {t | ∀ i, DisplaysTriplet (P i).1 t} D).isSome = true := by
      intro D hD
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hD
      rw [hblock x hx]
      rfl
    rw [build, ite_eq_left_of_eq_true _ _ (eq_true hC), ite_eq_right_of_eq_false _ _ (eq_false h1),
      ahoComponents_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨hparts, hsome⟩), recClusters,
      ite_eq_left_of_eq_true _ _ (eq_true h2), image_biUnion]
    congr 2
    refine biUnion_congr rfl fun x hx => ?_
    rw [hblock x hx, Option.getD_some]

/-- **Aho consensus is BUILD on the common triplets.** For a nonempty finite set of taxa $\alpha$
and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each represented by
its set of clusters) indexed by a nonempty finite set $\iota$, the BUILD algorithm applied to the
set of rooted triplets displayed by every tree of the profile succeeds and returns the clusters of
the Aho consensus tree.

Source: derived here; [M. Fischer and M. Hendriksen, *A survey of the monotonicity and
non-contradiction of consensus methods and supertree methods* (§2.2, p. 5)
][fischer2025monotonicity] assembles the Aho consensus tree with the BUILD algorithm. -/
theorem ahoTree_eq_some [Nonempty α] (P : ι → Hierarchy α) :
    ahoTree {t | ∀ i, DisplaysTriplet (P i).1 t} = some (ahoConsensus P).1 := by
  have hpos := Fintype.card_pos (α := α)
  unfold ahoTree
  rw [show Fintype.card α = Fintype.card α - 1 + 1 by omega]
  exact build_eq P _ univ univ_nonempty (by rw [card_univ]; omega)

end Build

/-! ### Profiles totally ordered by refinement -/

section Chain

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]

-- A rule whose block of `x` in each cluster `Y` of `T` is the largest cluster of `T` containing
-- `x` and not containing `Y` builds the clusters of `T`.
private theorem recClusters_eq_filter {β : Finset α → α → Finset α} (T : Hierarchy α)
    (hβ : ∀ Y ∈ T.1, 2 ≤ Y.card → ∀ x ∈ Y, β Y x ∈ T.1 ∧ x ∈ β Y x ∧ ¬ Y ⊆ β Y x ∧
      ∀ C ∈ T.1, x ∈ C → ¬ Y ⊆ C → C ⊆ β Y x) :
    ∀ n, ∀ Y ∈ T.1, Y.card ≤ n + 1 → recClusters β n Y = T.1.filter (· ⊆ Y) := by
  have small : ∀ Y ∈ T.1, Y.card ≤ 1 → ({Y} : Finset (Finset α)) = T.1.filter (· ⊆ Y) := by
    intro Y hY h1
    obtain ⟨y, rfl⟩ : ∃ y, Y = {y} :=
      card_eq_one.mp (le_antisymm h1 (card_pos.mpr (T.2.2.1 Y hY).1))
    ext C
    simp only [mem_singleton, mem_filter]
    constructor
    · rintro rfl
      exact ⟨hY, subset_rfl⟩
    · rintro ⟨hC, hCy⟩
      exact (Nonempty.subset_singleton_iff (T.2.2.1 C hC).1).mp hCy
  intro n
  induction n with
  | zero =>
    intro Y hY hcard
    rw [recClusters]
    exact small Y hY hcard
  | succ n ih =>
    intro Y hY hcard
    rw [recClusters]
    split_ifs with h
    · have hsub : ∀ x ∈ Y, β Y x ⊆ Y := by
        intro x hx
        obtain ⟨hB, hxB, hYB, -⟩ := hβ Y hY h x hx
        rcases T.2.2.2.2 (β Y x) hB Y hY with h' | h' | h'
        · exact h'
        · exact absurd h' hYB
        · exact absurd hx (disjoint_left.mp h' hxB)
      have hrec : ∀ x ∈ Y, recClusters β n (β Y x) = T.1.filter (· ⊆ β Y x) := by
        intro x hx
        obtain ⟨hB, -, hYB, -⟩ := hβ Y hY h x hx
        refine ih _ hB ?_
        have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub x hx, fun he => hYB he.symm.le⟩)
        omega
      ext C
      simp only [mem_insert, mem_biUnion, mem_filter]
      constructor
      · rintro (rfl | ⟨x, hx, hC⟩)
        · exact ⟨hY, subset_rfl⟩
        · rw [hrec x hx, mem_filter] at hC
          exact ⟨hC.1, hC.2.trans (hsub x hx)⟩
      · rintro ⟨hC, hCY⟩
        by_cases hCe : C = Y
        · exact Or.inl hCe
        · obtain ⟨x, hx⟩ := (T.2.2.1 C hC).1
          refine Or.inr ⟨x, hCY hx, ?_⟩
          rw [hrec x (hCY hx), mem_filter]
          exact ⟨hC, (hβ Y hY h x (hCY hx)).2.2.2 C hC hx fun hYC =>
            hCe (le_antisymm hCY hYC)⟩
    · exact small Y hY (by omega)

private theorem recHierarchy_eq [Nonempty α] {β : Finset α → α → Finset α}
    (hβp : IsProperPartition β) (T : Hierarchy α)
    (hβ : ∀ Y ∈ T.1, 2 ≤ Y.card → ∀ x ∈ Y, β Y x ∈ T.1 ∧ x ∈ β Y x ∧ ¬ Y ⊆ β Y x ∧
      ∀ C ∈ T.1, x ∈ C → ¬ Y ⊆ C → C ⊆ β Y x) :
    recHierarchy β hβp = T := by
  apply Subtype.ext
  change recClusters β (Fintype.card α - 1) univ = T.1
  rw [recClusters_eq_filter T hβ _ univ T.2.1
    (by rw [card_univ]; have := Fintype.card_pos (α := α); omega)]
  exact filter_true_of_mem fun C _ => subset_univ C

-- Both rules cut a cluster `Y` of a coarsest tree `P m` into its largest clusters inside `Y`.
omit [DecidableEq α] [Fintype ι] in
private theorem maxBlocks (T : Hierarchy α) (β : Finset α → α → Finset α)
    (hβ : ∀ Y ∈ T.1, 2 ≤ Y.card → ∀ x ∈ Y, ∀ M ∈ T.1, x ∈ M → ¬ Y ⊆ M →
      (∀ C ∈ T.1, x ∈ C → ¬ Y ⊆ C → C ⊆ M) → β Y x = M) :
    ∀ Y ∈ T.1, 2 ≤ Y.card → ∀ x ∈ Y, β Y x ∈ T.1 ∧ x ∈ β Y x ∧ ¬ Y ⊆ β Y x ∧
      ∀ C ∈ T.1, x ∈ C → ¬ Y ⊆ C → C ⊆ β Y x := by
  intro Y hY h x hx
  obtain ⟨M, hM, hxM, hYM, hmax⟩ := exists_maxBlock T h x
  rw [hβ Y hY h x hx M hM hxM hYM hmax]
  exact ⟨hM, hxM, hYM, hmax⟩

omit [DecidableEq α] [Fintype ι] in
private theorem subset_of_maxBlock {T : Hierarchy α} {Y M : Finset α} (hY : Y ∈ T.1)
    (hM : M ∈ T.1) {x : α} (hx : x ∈ Y) (hxM : x ∈ M) (hYM : ¬ Y ⊆ M) : M ⊆ Y := by
  rcases T.2.2.2.2 M hM Y hY with h | h | h
  · exact h
  · exact absurd h hYM
  · exact absurd hx (disjoint_left.mp h hxM)

variable [Nonempty ι]

/-- **Adams consensus of a profile with a coarsest tree.** For a nonempty finite set of taxa
$\alpha$ and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each
represented by its set of clusters) indexed by a nonempty finite set $\iota$, if every tree of the
profile refines one of its trees $T_m$ (every cluster of $T_m$ is a cluster of every $T_i$), then
the Adams consensus tree is $T_m$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.3, p. 8)][fischer2025monotonicity],
which states it for two trees $\tilde T \preceq \hat T$; the statement for any profile with a
tree that every tree of the profile refines is derived here. -/
theorem adamsConsensus_eq_of_le [Nonempty α] {P : ι → Hierarchy α} {m : ι}
    (hm : ∀ i, P m ≤ P i) : adamsConsensus P = P m := by
  refine recHierarchy_eq _ _ (maxBlocks (P m) _ fun Y hY h x hx M hM hxM hYM hmax => ?_)
  have hMY := subset_of_maxBlock hY hM hx hxM hYM
  ext y
  simp only [adamsBlock, mem_filter]
  constructor
  · rintro ⟨-, hall⟩
    obtain ⟨C, hC, hxC, hyC, hYC⟩ := hall m
    exact hmax C hC hxC hYC hyC
  · intro hy
    exact ⟨hMY hy, fun i => ⟨M, hm i hM, hxM, hy, hYM⟩⟩

/-- **Aho consensus of a profile with a coarsest tree.** For a nonempty finite set of taxa
$\alpha$ and a profile $(T_i)_{i \in \iota}$ of rooted phylogenetic trees on $\alpha$ (each
represented by its set of clusters) indexed by a nonempty finite set $\iota$, if every tree of the
profile refines one of its trees $T_m$ (every cluster of $T_m$ is a cluster of every $T_i$), then
the Aho consensus tree is $T_m$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (proof of Proposition 3.3, p. 8)][fischer2025monotonicity],
which states it for two trees $\tilde T \preceq \hat T$; the statement for any profile with a
tree that every tree of the profile refines is derived here. -/
theorem ahoConsensus_eq_of_le [Nonempty α] {P : ι → Hierarchy α} {m : ι}
    (hm : ∀ i, P m ≤ P i) : ahoConsensus P = P m := by
  refine recHierarchy_eq _ _ (maxBlocks (P m) _ fun Y hY h x hx M hM hxM hYM hmax => ?_)
  have hMY := subset_of_maxBlock hY hM hx hxM hYM
  ext y
  rw [mem_ahoBlock_aux P hx]
  constructor
  · intro hr
    obtain ⟨C, hC, hxC, hyC, hYC⟩ := sameBlock_of_relation P h m hr
    exact hmax C hC hxC hYC hyC
  · intro hy
    obtain ⟨w, hwY, hwM⟩ := not_subset.mp hYM
    exact Relation.ReflTransGen.single
      ⟨hx, hMY hy, w, hwY, fun i => ⟨M, hm i hM, hxM, hy, hwM⟩⟩

-- A profile totally ordered by refinement has a coarsest tree.
omit [DecidableEq α] [Fintype ι] in
private theorem exists_coarsest [Finite ι] {P : ι → Hierarchy α}
    (hP : ∀ i j, P i ≤ P j ∨ P j ≤ P i) : ∃ m, ∀ i, P m ≤ P i := by
  have := Fintype.ofFinite ι
  obtain ⟨m, -, hm⟩ := exists_min_image (univ : Finset ι) (fun i => (P i).1.card) univ_nonempty
  refine ⟨m, fun i => ?_⟩
  rcases hP m i with h | h
  · exact h
  · exact (Subtype.ext (eq_of_subset_of_card_le h (hm i (mem_univ i)))).ge

/-- **Adams consensus is monotone between totally ordered profiles.** For a nonempty finite set of
taxa $\alpha$ and profiles $(T_i)_{i \in \iota}$ and $(T'_i)_{i \in \iota}$ of rooted phylogenetic
trees on $\alpha$ (each represented by its set of clusters) indexed by a nonempty finite set
$\iota$, if $T'_i$ refines $T_i$ for every $i$ (every cluster of $T_i$ is a cluster of $T'_i$) and
each profile is totally ordered by refinement, then the Adams consensus tree of $(T'_i)_i$ refines
that of $(T_i)_i$.

Source: derived here, for Proposition 3.3 of [M. Fischer and M. Hendriksen, *A survey of the
monotonicity and non-contradiction of consensus methods and supertree methods* (pp. 7–8)
][fischer2025monotonicity], which states it assuming that only $(T'_i)_i$ is totally ordered. -/
theorem adamsConsensus_le_of_chain [Nonempty α] {P P' : ι → Hierarchy α} (h : P ≤ P')
    (hP : ∀ i j, P i ≤ P j ∨ P j ≤ P i) (hP' : ∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) :
    adamsConsensus P ≤ adamsConsensus P' := by
  obtain ⟨m, hm⟩ := exists_coarsest hP
  obtain ⟨m', hm'⟩ := exists_coarsest hP'
  rw [adamsConsensus_eq_of_le hm, adamsConsensus_eq_of_le hm']
  exact (hm m').trans (h m')

/-- **Aho consensus is monotone between totally ordered profiles.** For a nonempty finite set of
taxa $\alpha$ and profiles $(T_i)_{i \in \iota}$ and $(T'_i)_{i \in \iota}$ of rooted phylogenetic
trees on $\alpha$ (each represented by its set of clusters) indexed by a nonempty finite set
$\iota$, if $T'_i$ refines $T_i$ for every $i$ (every cluster of $T_i$ is a cluster of $T'_i$) and
each profile is totally ordered by refinement, then the Aho consensus tree of $(T'_i)_i$ refines
that of $(T_i)_i$.

Source: derived here, for Proposition 3.3 of [M. Fischer and M. Hendriksen, *A survey of the
monotonicity and non-contradiction of consensus methods and supertree methods* (pp. 7–8)
][fischer2025monotonicity], which states it assuming that only $(T'_i)_i$ is totally ordered. -/
theorem ahoConsensus_le_of_chain [Nonempty α] {P P' : ι → Hierarchy α} (h : P ≤ P')
    (hP : ∀ i j, P i ≤ P j ∨ P j ≤ P i) (hP' : ∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) :
    ahoConsensus P ≤ ahoConsensus P' := by
  obtain ⟨m, hm⟩ := exists_coarsest hP
  obtain ⟨m', hm'⟩ := exists_coarsest hP'
  rw [ahoConsensus_eq_of_le hm, ahoConsensus_eq_of_le hm']
  exact (hm m').trans (h m')

end Chain

/-! ### Failure of monotonicity and of non-contradiction -/

section Examples

-- The rooted tree on `Fin n` with the given clusters besides the root and the leaves.
private def tree {n : ℕ} (S : Finset (Finset (Fin n)))
    (h : IsHierarchy (univ : Finset (Fin n)) (insert univ (S ∪ univ.image ({·})))) :
    Hierarchy (Fin n) :=
  ⟨insert univ (S ∪ univ.image ({·})), h⟩

-- The trees of the counterexamples.
private def T₅a : Hierarchy (Fin 5) :=
  tree {{0, 1, 2}, {0, 1, 2, 3}} (by unfold IsHierarchy; decide)
private def T₅b : Hierarchy (Fin 5) :=
  tree {{0, 1}, {2, 3}} (by unfold IsHierarchy; decide)
private def T₅c : Hierarchy (Fin 5) :=
  tree {{0, 1}, {2, 3}, {0, 1, 2, 3}} (by unfold IsHierarchy; decide)
private def T₆a : Hierarchy (Fin 6) :=
  tree {{0, 1}, {0, 1, 2}, {4, 5}, {3, 4, 5}} (by
    unfold IsHierarchy; decide +kernel)
private def T₆b : Hierarchy (Fin 6) :=
  tree {{0, 4}, {0, 3, 4}, {1, 5}, {1, 2, 5}} (by
    unfold IsHierarchy; decide +kernel)
private def T₄a : Hierarchy (Fin 4) :=
  tree {{0, 1, 2}} (by unfold IsHierarchy; decide)
private def T₄b : Hierarchy (Fin 4) :=
  tree {{0, 1}} (by unfold IsHierarchy; decide)
private def T₄c : Hierarchy (Fin 4) :=
  tree {{0, 1}, {0, 1, 2}} (by unfold IsHierarchy; decide)

/-- **Adams consensus is not monotonic.** There are profiles $(T_1, T_2)$ and $(T'_1, T'_2)$ of
rooted phylogenetic trees on five taxa (each represented by its set of clusters), with $T'_i$
refining $T_i$ for each $i$ (every cluster of $T_i$ is a cluster of $T'_i$), such that the Adams
consensus tree of $(T'_1, T'_2)$ does not refine that of $(T_1, T_2)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.2, p. 7)][fischer2025monotonicity]. -/
theorem not_monotone_adamsConsensus :
    ¬ Monotone (adamsConsensus : (Fin 2 → Hierarchy (Fin 5)) → Hierarchy (Fin 5)) := by
  intro h
  have hle : ![T₅a, T₅b] ≤ ![T₅a, T₅c] := by decide
  have h₁ : ({2, 3} : Finset (Fin 5)) ∈ (adamsConsensus ![T₅a, T₅b]).1 := by decide
  have h₂ : ({2, 3} : Finset (Fin 5)) ∉ (adamsConsensus ![T₅a, T₅c]).1 := by decide
  exact h₂ (h hle h₁)

/-- **Aho consensus is not monotonic.** There are profiles $(T_1, T_2)$ and $(T'_1, T'_2)$ of
rooted phylogenetic trees on five taxa (each represented by its set of clusters), with $T'_i$
refining $T_i$ for each $i$ (every cluster of $T_i$ is a cluster of $T'_i$), such that the Aho
consensus tree of $(T'_1, T'_2)$ does not refine that of $(T_1, T_2)$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.2, p. 7)][fischer2025monotonicity]. -/
theorem not_monotone_ahoConsensus :
    ¬ Monotone (ahoConsensus : (Fin 2 → Hierarchy (Fin 5)) → Hierarchy (Fin 5)) := by
  intro h
  have hle : ![T₅a, T₅b] ≤ ![T₅a, T₅c] := by decide
  have h₁ : ({2, 3} : Finset (Fin 5)) ∈ (ahoConsensus ![T₅a, T₅b]).1 := by decide
  have h₂ : ({2, 3} : Finset (Fin 5)) ∉ (ahoConsensus ![T₅a, T₅c]).1 := by decide
  exact h₂ (h hle h₁)

/-- **Adams consensus can fail monotonicity on a totally ordered refinement.** There are profiles
$(T_1, T_2)$ and $(T'_1, T'_2)$ of rooted phylogenetic trees on four taxa (each represented by its
set of clusters), with $T'_i$ refining $T_i$ for each $i$ (every cluster of $T_i$ is a cluster of
$T'_i$), with $T'_2$ refining $T'_1$ and any two trees of $(T'_1, T'_2)$ comparable by refinement,
such that the Adams consensus tree of $(T'_1, T'_2)$ does not refine that of $(T_1, T_2)$.

Source: derived here. -/
theorem exists_not_le_adamsConsensus_of_chain :
    ∃ P P' : Fin 2 → Hierarchy (Fin 4), P ≤ P' ∧ P' 0 ≤ P' 1 ∧
      (∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) ∧ ¬ adamsConsensus P ≤ adamsConsensus P' := by
  refine ⟨![T₄a, T₄b], ![T₄a, T₄c], by decide, by decide, by decide, fun h => ?_⟩
  have h₁ : ({0, 1} : Finset (Fin 4)) ∈ (adamsConsensus ![T₄a, T₄b]).1 := by decide
  have h₂ : ({0, 1} : Finset (Fin 4)) ∉ (adamsConsensus ![T₄a, T₄c]).1 := by decide
  exact h₂ (h h₁)

/-- **Aho consensus can fail monotonicity on a totally ordered refinement.** There are profiles
$(T_1, T_2)$ and $(T'_1, T'_2)$ of rooted phylogenetic trees on four taxa (each represented by its
set of clusters), with $T'_i$ refining $T_i$ for each $i$ (every cluster of $T_i$ is a cluster of
$T'_i$), with $T'_2$ refining $T'_1$ and any two trees of $(T'_1, T'_2)$ comparable by refinement,
such that the Aho consensus tree of $(T'_1, T'_2)$ does not refine that of $(T_1, T_2)$.

Source: derived here. -/
theorem exists_not_le_ahoConsensus_of_chain :
    ∃ P P' : Fin 2 → Hierarchy (Fin 4), P ≤ P' ∧ P' 0 ≤ P' 1 ∧
      (∀ i j, P' i ≤ P' j ∨ P' j ≤ P' i) ∧ ¬ ahoConsensus P ≤ ahoConsensus P' := by
  refine ⟨![T₄a, T₄b], ![T₄a, T₄c], by decide, by decide, by decide, fun h => ?_⟩
  have h₁ : ({0, 1} : Finset (Fin 4)) ∈ (ahoConsensus ![T₄a, T₄b]).1 := by decide
  have h₂ : ({0, 1} : Finset (Fin 4)) ∉ (ahoConsensus ![T₄a, T₄c]).1 := by decide
  exact h₂ (h h₁)

/-- **Adams consensus is not non-contradictory.** There is a profile $(T_1, T_2)$ of rooted
phylogenetic trees on six taxa (each represented by its set of clusters) whose Adams consensus tree
has a cluster that is not compatible with $T_1$ and not compatible with $T_2$: for each $i$ it
overlaps some cluster of $T_i$ without either containing the other.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.4, p. 8)][fischer2025monotonicity]. -/
theorem not_isNonContradictory_adamsConsensus :
    ¬ IsNonContradictory (adamsConsensus : (Fin 2 → Hierarchy (Fin 6)) → Hierarchy (Fin 6)) := by
  intro h
  have h₁ : ({1, 2} : Finset (Fin 6)) ∈ (adamsConsensus ![T₆a, T₆b]).1 := by decide
  obtain ⟨i, hi⟩ := isNonContradictory_iff.mp h _ _ h₁
  revert hi
  rw [isCompatibleWith_iff]
  revert i
  decide

/-- **Aho consensus is not non-contradictory.** There is a profile $(T_1, T_2)$ of rooted
phylogenetic trees on six taxa (each represented by its set of clusters) whose Aho consensus tree
has a cluster that is not compatible with $T_1$ and not compatible with $T_2$: for each $i$ it
overlaps some cluster of $T_i$ without either containing the other.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Proposition 3.4, p. 8)][fischer2025monotonicity]. -/
theorem not_isNonContradictory_ahoConsensus :
    ¬ IsNonContradictory (ahoConsensus : (Fin 2 → Hierarchy (Fin 6)) → Hierarchy (Fin 6)) := by
  intro h
  have h₁ : ({1, 2} : Finset (Fin 6)) ∈ (ahoConsensus ![T₆a, T₆b]).1 := by decide
  obtain ⟨i, hi⟩ := isNonContradictory_iff.mp h _ _ h₁
  revert hi
  rw [isCompatibleWith_iff]
  revert i
  decide

end Examples

end Domains.Biology.Phylogenetics.AdamsAhoConsensus
