/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.SiblingPartition
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-!
# Triplet supertrees: the score change of a subtree prune and regraft

A rooted phylogenetic tree with leaf set `S` is given by its cluster system, a hierarchy on `S`.
For a finite family `P` of cluster systems (the input trees) and a cluster system `H` (the
supertree), `supertreeTripletScore P H` counts, over the input trees, the rooted triplets `ab|c`
on three taxa that are leaves of both the input tree and `H` and that both display. For the cluster
`V` of a non-root vertex of a rooted tree and the cluster `Y` of a vertex outside the subtree below
it, `pruneRegraft H V Y` prunes that subtree and regrafts it above the vertex with cluster `Y`, and
`tripletSum P A B C` adds up, over the triplets `ab|c` with `a ∈ A`, `b ∈ B` and `c ∈ C`, the
number of input trees displaying each on three of their leaves.

## Main results

* `isHierarchy_pruneRegraft`: pruning a cluster `V` of a hierarchy on `S` and regrafting it above
  a cluster disjoint from `V` gives a hierarchy on `S`.
* `displayedTriplets_pruneRegraft`: if `V`, `Y`, `Z` are pairwise disjoint clusters of a
  hierarchy and `Y ∪ Z` and `V ∪ Y ∪ Z` are clusters too, regrafting `V` above `Y` removes the
  displayed triplets of `YZ|V`, adds those of `VY|Z` and keeps every other displayed triplet.
* `supertreeTripletScore_pruneRegraft_sub`: under the same hypotheses the score changes by
  `tripletSum P V Y Z - tripletSum P Y Z V`.
* `supertreeTripletScore_pruneRegraft_sub_of_isBinaryHierarchy`: the same change for a binary
  hierarchy and an immediate triplet `yz ⋈ v`.
* `supertreeTripletScore_pruneRegraft_sub_pruneRegraft`: if `Y`, `Z` and `Y ∪ Z` are clusters of
  a hierarchy, `Y` and `Z` are disjoint, and `V` is a cluster disjoint from `Y ∪ Z`, regrafting
  `V` above `Y` instead of above `Y ∪ Z` changes the score by the same amount.

## Implementation notes

A triplet `ab|c` is recorded as the triple `(a, b, c)` with `a < b`, so the taxa carry a linear
order. The leaves of a cluster system are the taxa of its clusters.

## References

* [H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of
  life*][lin2009triplet]
-/

public section

namespace Domains.Biology.Phylogenetics.TripletSupertreeSPR

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (Triplet DisplaysTriplet IsHierarchy)
open Cslib.Bioinformatics.Phylogenetics.SiblingPartition (childClusters)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)

/-- Whether a cluster system displays a triplet is decidable: it asks for a cluster that contains
the first two taxa of the triplet and not the third. -/
instance instDecidableDisplaysTriplet {β : Type*} [DecidableEq β] (H : Finset (Finset β))
    (t : Triplet β) : Decidable (DisplaysTriplet H t) :=
  inferInstanceAs (Decidable (∃ C ∈ H, t.x ∈ C ∧ t.y ∈ C ∧ t.z ∉ C))

variable {α : Type*} {ι : Type*} [Fintype ι]

/-- **Displayed triplets.** For taxa from a linearly ordered type, the leaves of a family $H$ of
finite sets of taxa (a cluster system) are the taxa lying in some member of $H$. The set
$\mathrm{Tr}(H)$ consists of the triples $(a, b, c)$ of leaves of $H$ with $a < b$ such that some
member of $H$ contains $a$ and $b$ but not $c$; each records the rooted triplet $ab|c$ that $H$
displays, the triplets $ab|c$ and $ba|c$ being the same.

Source: introduced here, for the set $\mathrm{Tr}(T)$ of triplets of a tree $T$ in
[H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of life*
(Methods, *The triplet supertree problem*, first paragraph)][lin2009triplet], which is defined
there for rooted fully binary trees. -/
def displayedTriplets [LinearOrder α] (H : Finset (Finset α)) : Finset (α × α × α) :=
  (H.sup id ×ˢ H.sup id ×ˢ H.sup id).filter fun p =>
    p.1 < p.2.1 ∧ DisplaysTriplet H ⟨p.1, p.2.1, p.2.2⟩

/-- **Triplet supertree score.** For a finite family $P = (P_i)_{i \in \iota}$ of cluster systems
on taxa from a linearly ordered type (the input trees) and a cluster system $H$ (the supertree),
$S(P, H) = \sum_{i \in \iota} |\mathrm{Tr}(P_i) \cap \mathrm{Tr}(H)|$, where $\mathrm{Tr}(G)$ is
the set of rooted triplets $ab|c$ on three leaves of $G$ (taxa lying in a cluster of $G$) that
$G$ displays: some cluster of $G$ contains $a$ and $b$ but not $c$. The input trees may have
different leaf sets, and a triplet counts for $P_i$ only when its three taxa are leaves of $P_i$,
unlike a score for gene trees that all share one taxon set.

Source: introduced here, for the triplet-similarity score $S(P, T^*)$ of
[H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of life*
(Definition 1)][lin2009triplet], which is defined there for rooted fully binary trees. -/
def supertreeTripletScore [LinearOrder α] (P : ι → Finset (Finset α)) (H : Finset (Finset α)) : ℕ :=
  ∑ i, (displayedTriplets (P i) ∩ displayedTriplets H).card

/-- **Triplet summation.** For a finite family $P = (P_i)_{i \in \iota}$ of cluster systems on taxa
from a linearly ordered type and finite sets $A$, $B$, $C$ of taxa,
$\sigma_P(AB|C) = \sum_{a \in A} \sum_{b \in B} \sum_{c \in C} \sigma_P(ab|c)$, where
$\sigma_P(ab|c)$ is the number of indices $i$ such that $a \ne b$ and $P_i$ displays the triplet
$ab|c$ on three of its leaves (taxa lying in a cluster of $P_i$): some cluster of $P_i$ contains
$a$ and $b$ but not $c$.

Source: introduced here, for the triplet summation function $\sigma_P$ of
[H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of life*
(Definitions 7 and 9)][lin2009triplet], which is defined there for pairwise disjoint sets of
leaves of rooted fully binary trees. -/
def tripletSum [LinearOrder α] (P : ι → Finset (Finset α)) (A B C : Finset α) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
    (univ.filter fun i => (min a b, max a b, c) ∈ displayedTriplets (P i)).card

/-- **Triplet blocks.** For finite sets $A$, $B$, $C$ of taxa from a linearly ordered type, $AB|C$
is the set of the triples $(\min(a, b), \max(a, b), c)$ with $a \in A$, $b \in B$ and $c \in C$.
When $A$, $B$ and $C$ are pairwise disjoint, each such triple records the rooted triplet $ab|c$ on
three distinct taxa.

Source: introduced here, for the triplet sets $AB|C$ of
[H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of life*
(Definition 7)][lin2009triplet], which are defined there for pairwise disjoint sets of leaves. -/
def tripletBlock [LinearOrder α] (A B C : Finset α) : Finset (α × α × α) :=
  (A ×ˢ B ×ˢ C).image fun p => (min p.1 p.2.1, max p.1 p.2.1, p.2.2)

/-- **Subtree prune and regraft on cluster systems.** For a family $H$ of finite sets of taxa and
finite sets $V$, $Y$ of taxa: every member $C \subseteq V$ of $H$ is kept; every other member $C$
is replaced by $C \cup V$ when $Y \setminus V \subsetneq C \setminus V$ and by $C \setminus V$
otherwise; and the set $V \cup Y$ is added. When $H$ is the cluster system of a rooted tree, $V$
is the cluster of a vertex $v$ other than the root and $Y$ is the cluster of a vertex $y$ outside
the subtree below $v$, this is the cluster system of the tree obtained by pruning the subtree below
$v$, suppressing the old parent of $v$ if it is left with one child, and regrafting the subtree on
a new vertex placed on the edge above $y$, or above the root when $y$ is the root.

Source: introduced here, for the operation $\mathrm{SPR}_T(v, y)$ of
[H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of life*
(Definitions 3 and 4)][lin2009triplet], which is defined there for rooted fully binary trees and
every vertex $y$ outside the subtree below $v$. -/
def pruneRegraft [DecidableEq α] (H : Finset (Finset α)) (V Y : Finset α) : Finset (Finset α) :=
  insert (V ∪ Y)
    (H.image fun C => if C ⊆ V then C else if Y \ V ⊂ C \ V then C ∪ V else C \ V)

/-- **Immediate triplets.** For a family $H$ of finite sets of taxa and finite sets $Y$, $Z$, $V$
of taxa, $yz \bowtie v$ holds when, for some member $A$ of $H$ and some child $B$ of $A$, the sets
$Y \ne Z$ are both children of $B$ and $V \ne B$ is a child of $A$; a child of a set $C$ is a member
$D \subsetneq C$ of $H$ such that no member $E$ of $H$ satisfies $D \subsetneq E \subsetneq C$.

Source: introduced here, for the immediate triplets $yz \bowtie v$ of
[H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree of life*
(Definition 6)][lin2009triplet], which are defined there for rooted fully binary trees. -/
def IsImmediateTriplet [DecidableEq α] (H : Finset (Finset α)) (Y Z V : Finset α) : Prop :=
  ∃ A ∈ H, ∃ B ∈ childClusters H A, Y ∈ childClusters H B ∧ Z ∈ childClusters H B ∧ Y ≠ Z ∧
    V ∈ childClusters H A ∧ B ≠ V

/-! ### Unfolding lemmas -/

-- Membership in `displayedTriplets`.
theorem mem_displayedTriplets [LinearOrder α] {H : Finset (Finset α)} {a b c : α} :
    (a, b, c) ∈ displayedTriplets H ↔ a < b ∧ c ∈ H.sup id ∧ DisplaysTriplet H ⟨a, b, c⟩ := by
  simp only [displayedTriplets, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨-, -, hc⟩, hab, h⟩
    exact ⟨hab, hc, h⟩
  · rintro ⟨hab, hc, h⟩
    obtain ⟨C, hC, ha, hb, -⟩ := id h
    exact ⟨⟨mem_sup.2 ⟨C, hC, ha⟩, mem_sup.2 ⟨C, hC, hb⟩, hc⟩, hab, h⟩

-- Unfolds `displayedTriplets`.
theorem displayedTriplets_def [LinearOrder α] (H : Finset (Finset α)) :
    displayedTriplets H = (H.sup id ×ˢ H.sup id ×ˢ H.sup id).filter fun p =>
      p.1 < p.2.1 ∧ DisplaysTriplet H ⟨p.1, p.2.1, p.2.2⟩ := by
  rw [displayedTriplets]

-- Unfolds `supertreeTripletScore`.
theorem supertreeTripletScore_def [LinearOrder α] (P : ι → Finset (Finset α))
    (H : Finset (Finset α)) :
    supertreeTripletScore P H = ∑ i, (displayedTriplets (P i) ∩ displayedTriplets H).card := by
  rw [supertreeTripletScore]

-- Unfolds `tripletSum`.
theorem tripletSum_def [LinearOrder α] (P : ι → Finset (Finset α)) (A B C : Finset α) :
    tripletSum P A B C = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
      (univ.filter fun i => (min a b, max a b, c) ∈ displayedTriplets (P i)).card := by
  rw [tripletSum]

-- Unfolds `tripletBlock`.
theorem tripletBlock_def [LinearOrder α] (A B C : Finset α) :
    tripletBlock A B C = (A ×ˢ B ×ˢ C).image fun p => (min p.1 p.2.1, max p.1 p.2.1, p.2.2) := by
  rw [tripletBlock]

-- Unfolds `pruneRegraft`.
theorem pruneRegraft_def [DecidableEq α] (H : Finset (Finset α)) (V Y : Finset α) :
    pruneRegraft H V Y = insert (V ∪ Y)
      (H.image fun C => if C ⊆ V then C else if Y \ V ⊂ C \ V then C ∪ V else C \ V) := by
  rw [pruneRegraft]

-- Unfolds `IsImmediateTriplet`.
theorem isImmediateTriplet_iff [DecidableEq α] {H : Finset (Finset α)} {Y Z V : Finset α} :
    IsImmediateTriplet H Y Z V ↔ ∃ A ∈ H, ∃ B ∈ childClusters H A, Y ∈ childClusters H B ∧
      Z ∈ childClusters H B ∧ Y ≠ Z ∧ V ∈ childClusters H A ∧ B ≠ V := Iff.rfl

-- Membership in `tripletBlock`.
theorem mem_tripletBlock [LinearOrder α] {A B C : Finset α} {p : α × α × α} :
    p ∈ tripletBlock A B C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, (min a b, max a b, c) = p := by
  simp only [tripletBlock, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, c, ⟨ha, hb, hc⟩, h⟩
    exact ⟨a, ha, b, hb, c, hc, h⟩
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    exact ⟨a, b, c, ⟨ha, hb, hc⟩, h⟩

/-! ### Triplet blocks of disjoint sets -/

private theorem mem_tripletBlock_of_disjoint [LinearOrder α] {A B C : Finset α} (hAB : Disjoint A B)
    {a b c : α} :
    (a, b, c) ∈ tripletBlock A B C ↔ a < b ∧ c ∈ C ∧ (a ∈ A ∧ b ∈ B ∨ a ∈ B ∧ b ∈ A) := by
  rw [mem_tripletBlock]
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    have hxy : x ≠ y := fun e => disjoint_left.1 hAB hx (e ▸ hy)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · rw [min_eq_left hlt.le] at h1
      rw [max_eq_right hlt.le] at h2
      subst h1 h2
      exact ⟨hlt, hz, Or.inl ⟨hx, hy⟩⟩
    · rw [min_eq_right hlt.le] at h1
      rw [max_eq_left hlt.le] at h2
      subst h1 h2
      exact ⟨hlt, hz, Or.inr ⟨hy, hx⟩⟩
  · rintro ⟨hab, hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨a, ha, b, hb, c, hc, by rw [min_eq_left hab.le, max_eq_right hab.le]⟩
    · exact ⟨b, hb, a, ha, c, hc, by rw [min_eq_right hab.le, max_eq_left hab.le]⟩

/-! ### One move of a pruned subtree past a sibling -/

/-- A set nested with or disjoint from `D` that contains a point of `D` and a point of a set `E`
disjoint from `D` contains `D`. -/
private theorem subset_of_mem_of_mem {C D E : Finset α} (h : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    (hDE : Disjoint D E) {x y : α} (hxD : x ∈ D) (hxC : x ∈ C) (hyE : y ∈ E) (hyC : y ∈ C) :
    D ⊆ C := by
  rcases h with h | h | h
  · exact absurd (h hyC) (disjoint_right.1 hDE hyE)
  · exact h
  · exact absurd hxD (disjoint_left.1 h hxC)

private theorem ne_union_left [DecidableEq α] {Y Z : Finset α} (hZne : Z.Nonempty)
    (hYZ : Disjoint Y Z) :
    Y ≠ Y ∪ Z :=
  fun e => hZne.ne_empty (disjoint_self_iff_empty _ |>.1 (hYZ.mono_left (union_eq_left.1 e.symm)))

private theorem sup_moveDown [DecidableEq α] {H : Finset (Finset α)} {V Y Z : Finset α} (hV : V ∈ H)
    (hY : Y ∈ H) (hZ : Z ∈ H) (hYB : Y ≠ Y ∪ Z) (hZB : Z ≠ Y ∪ Z) :
    (insert (V ∪ Y) (H.erase (Y ∪ Z))).sup id = H.sup id := by
  ext x
  simp only [mem_sup, mem_insert, mem_erase, id]
  constructor
  · rintro ⟨C, rfl | ⟨-, hC⟩, hx⟩
    · rcases mem_union.1 hx with hx | hx
      · exact ⟨V, hV, hx⟩
      · exact ⟨Y, hY, hx⟩
    · exact ⟨C, hC, hx⟩
  · rintro ⟨C, hC, hx⟩
    by_cases hCB : C = Y ∪ Z
    · subst hCB
      rcases mem_union.1 hx with hx | hx
      · exact ⟨Y, Or.inr ⟨hYB, hY⟩, hx⟩
      · exact ⟨Z, Or.inr ⟨hZB, hZ⟩, hx⟩
    · exact ⟨C, Or.inr ⟨hCB, hC⟩, hx⟩

private theorem displayedTriplets_moveDown [LinearOrder α] {H : Finset (Finset α)}
    (hlam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    {V Y Z : Finset α} (hV : V ∈ H) (hY : Y ∈ H) (hZ : Z ∈ H)
    (hP : V ∪ (Y ∪ Z) ∈ H) (hVne : V.Nonempty) (hYne : Y.Nonempty) (hZne : Z.Nonempty)
    (hVY : Disjoint V Y) (hVZ : Disjoint V Z) (hYZ : Disjoint Y Z) :
    displayedTriplets (insert (V ∪ Y) (H.erase (Y ∪ Z))) =
      (displayedTriplets H \ tripletBlock Y Z V) ∪ tripletBlock V Y Z := by
  have hVB : Disjoint V (Y ∪ Z) := disjoint_union_right.2 ⟨hVY, hVZ⟩
  have hYB : Y ≠ Y ∪ Z := ne_union_left hZne hYZ
  have hZB : Z ≠ Y ∪ Z := by
    rw [union_comm]; exact ne_union_left hYne hYZ.symm
  have hPB : V ∪ (Y ∪ Z) ≠ Y ∪ Z := by
    rw [union_comm]; exact (ne_union_left hVne hVB.symm).symm
  ext ⟨a, b, c⟩
  rw [mem_union, mem_sdiff, mem_displayedTriplets, mem_displayedTriplets,
    sup_moveDown hV hY hZ hYB hZB, mem_tripletBlock_of_disjoint hYZ,
    mem_tripletBlock_of_disjoint hVY]
  constructor
  · rintro ⟨hab, hc, C, hC, ha, hb, hcC⟩
    rcases mem_insert.1 hC with rfl | hC
    · have hcV : c ∉ V := fun h => hcC (mem_union_left Y h)
      have hcY : c ∉ Y := fun h => hcC (mem_union_right V h)
      have hnot : ¬(a < b ∧ c ∈ V ∧ (a ∈ Y ∧ b ∈ Z ∨ a ∈ Z ∧ b ∈ Y)) := fun h => hcV h.2.1
      rcases mem_union.1 ha with haV | haY <;> rcases mem_union.1 hb with hbV | hbY
      · exact Or.inl ⟨⟨hab, hc, V, hV, haV, hbV, hcV⟩, hnot⟩
      · by_cases hcZ : c ∈ Z
        · exact Or.inr ⟨hab, hcZ, Or.inl ⟨haV, hbY⟩⟩
        · refine Or.inl ⟨⟨hab, hc, V ∪ (Y ∪ Z), hP, mem_union_left _ haV,
            mem_union_right _ (mem_union_left _ hbY), ?_⟩, hnot⟩
          simp only [mem_union, not_or]
          exact ⟨hcV, hcY, hcZ⟩
      · by_cases hcZ : c ∈ Z
        · exact Or.inr ⟨hab, hcZ, Or.inr ⟨haY, hbV⟩⟩
        · refine Or.inl ⟨⟨hab, hc, V ∪ (Y ∪ Z), hP, mem_union_right _ (mem_union_left _ haY),
            mem_union_left _ hbV, ?_⟩, hnot⟩
          simp only [mem_union, not_or]
          exact ⟨hcV, hcY, hcZ⟩
      · exact Or.inl ⟨⟨hab, hc, Y, hY, haY, hbY, hcY⟩, hnot⟩
    · obtain ⟨hCB, hC⟩ := mem_erase.1 hC
      refine Or.inl ⟨⟨hab, hc, C, hC, ha, hb, hcC⟩, ?_⟩
      rintro ⟨-, hcV, hyz⟩
      have hBC : Y ∪ Z ⊆ C := by
        rcases hyz with ⟨haY, hbZ⟩ | ⟨haZ, hbY⟩
        · exact union_subset (subset_of_mem_of_mem (hlam C hC Y hY) hYZ haY ha hbZ hb)
            (subset_of_mem_of_mem (hlam C hC Z hZ) hYZ.symm hbZ hb haY ha)
        · exact union_subset (subset_of_mem_of_mem (hlam C hC Y hY) hYZ hbY hb haZ ha)
            (subset_of_mem_of_mem (hlam C hC Z hZ) hYZ.symm haZ ha hbY hb)
      obtain ⟨y, hy⟩ := hYne
      rcases hlam C hC (V ∪ (Y ∪ Z)) hP with h | h | h
      · obtain ⟨x, hxC, hxB⟩ := not_subset.1 fun h' : C ⊆ Y ∪ Z => hCB (Subset.antisymm h' hBC)
        have hxV : x ∈ V := (mem_union.1 (h hxC)).resolve_right hxB
        rcases hlam C hC V hV with h' | h' | h'
        · exact disjoint_left.1 hVY (h' (hBC (mem_union_left Z hy))) hy
        · exact hcC (h' hcV)
        · exact disjoint_left.1 h' hxC hxV
      · exact hcC (h (mem_union_left _ hcV))
      · exact disjoint_left.1 h (hBC (mem_union_left Z hy))
          (mem_union_right V (mem_union_left Z hy))
  · rintro (⟨⟨hab, hc, C, hC, ha, hb, hcC⟩, hnot⟩ | ⟨hab, hcZ, hvy⟩)
    · refine ⟨hab, hc, ?_⟩
      by_cases hCB : C = Y ∪ Z
      · subst hCB
        have hPmem : V ∪ (Y ∪ Z) ∈ insert (V ∪ Y) (H.erase (Y ∪ Z)) :=
          mem_insert_of_mem (mem_erase.2 ⟨hPB, hP⟩)
        rcases mem_union.1 ha with haY | haZ <;> rcases mem_union.1 hb with hbY | hbZ
        · exact ⟨Y, mem_insert_of_mem (mem_erase.2 ⟨hYB, hY⟩), haY, hbY,
            fun h => hcC (mem_union_left Z h)⟩
        · have hcV : c ∉ V := fun hcV => hnot ⟨hab, hcV, Or.inl ⟨haY, hbZ⟩⟩
          exact ⟨V ∪ (Y ∪ Z), hPmem, mem_union_right V ha, mem_union_right V hb,
            fun h => (mem_union.1 h).elim hcV hcC⟩
        · have hcV : c ∉ V := fun hcV => hnot ⟨hab, hcV, Or.inr ⟨haZ, hbY⟩⟩
          exact ⟨V ∪ (Y ∪ Z), hPmem, mem_union_right V ha, mem_union_right V hb,
            fun h => (mem_union.1 h).elim hcV hcC⟩
        · exact ⟨Z, mem_insert_of_mem (mem_erase.2 ⟨hZB, hZ⟩), haZ, hbZ,
            fun h => hcC (mem_union_right Y h)⟩
      · exact ⟨C, mem_insert_of_mem (mem_erase.2 ⟨hCB, hC⟩), ha, hb, hcC⟩
    · have hcVY : c ∉ V ∪ Y := fun h => (mem_union.1 h).elim
        (fun hcV => disjoint_left.1 hVZ hcV hcZ) (fun hcY => disjoint_left.1 hYZ hcY hcZ)
      refine ⟨hab, mem_sup.2 ⟨Z, hZ, hcZ⟩, V ∪ Y, mem_insert_self _ _, ?_, ?_, hcVY⟩
      · rcases hvy with ⟨ha, -⟩ | ⟨ha, -⟩
        · exact mem_union_left _ ha
        · exact mem_union_right _ ha
      · rcases hvy with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact mem_union_right _ hb
        · exact mem_union_left _ hb

-- For a target `Y` disjoint from `V`, the test `Y \ V ⊂ C \ V` of `pruneRegraft` reads `Y ⊂ C \ V`.
private theorem pruneRegraft_of_disjoint [DecidableEq α] (H : Finset (Finset α)) {V Y : Finset α}
    (hVY : Disjoint V Y) : pruneRegraft H V Y = insert (V ∪ Y)
      (H.image fun C => if C ⊆ V then C else if Y ⊂ C \ V then C ∪ V else C \ V) := by
  rw [pruneRegraft_def, sdiff_eq_self_of_disjoint hVY.symm]

private theorem pruneRegraft_eq_moveDown [DecidableEq α] {H : Finset (Finset α)}
    (hlam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    {V Y Z : Finset α} (hV : V ∈ H) (hZ : Z ∈ H) (hB : Y ∪ Z ∈ H)
    (hP : V ∪ (Y ∪ Z) ∈ H) (hVne : V.Nonempty) (hYne : Y.Nonempty) (hZne : Z.Nonempty)
    (hVY : Disjoint V Y) (hVZ : Disjoint V Z) (hYZ : Disjoint Y Z) :
    pruneRegraft H V Y = insert (V ∪ Y) (H.erase (Y ∪ Z)) := by
  have hVB : Disjoint V (Y ∪ Z) := disjoint_union_right.2 ⟨hVY, hVZ⟩
  have hYsB : Y ⊂ Y ∪ Z :=
    Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, ne_union_left hZne hYZ⟩
  have hPB : V ∪ (Y ∪ Z) ≠ Y ∪ Z := by
    rw [union_comm]; exact (ne_union_left hVne hVB.symm).symm
  have hf : ∀ C ∈ H, (if C ⊆ V then C else if Y ⊂ C \ V then C ∪ V else C \ V) =
      if C = Y ∪ Z then V ∪ (Y ∪ Z) else C := by
    intro C hC
    by_cases hCV : C ⊆ V
    · have hCB : C ≠ Y ∪ Z := by
        rintro rfl
        obtain ⟨y, hy⟩ := hYne
        exact disjoint_left.1 hVY (hCV (mem_union_left Z hy)) hy
      rw [ite_eq_left hCV, ite_eq_right hCB]
    · rw [ite_eq_right hCV]
      rcases hlam C hC V hV with h | h | h
      · exact absurd h hCV
      · have hCB : C ≠ Y ∪ Z := by
          rintro rfl
          obtain ⟨v, hv⟩ := hVne
          exact disjoint_left.1 hVB hv (h hv)
        have hBC : Y ∪ Z ⊆ C := by
          rcases hlam C hC (V ∪ (Y ∪ Z)) hP with h' | h' | h'
          · rcases hlam C hC (Y ∪ Z) hB with h'' | h'' | h''
            · obtain ⟨v, hv⟩ := hVne
              exact absurd (h'' (h hv)) (disjoint_left.1 hVB hv)
            · exact h''
            · exfalso
              apply hCV
              intro x hx
              exact (mem_union.1 (h' hx)).resolve_right (disjoint_left.1 h'' hx)
          · exact subset_union_right.trans h'
          · obtain ⟨v, hv⟩ := hVne
            exact absurd (mem_union_left _ hv) (disjoint_left.1 h' (h hv))
        have hYC : Y ⊂ C \ V :=
          Finset.ssubset_of_ssubset_of_subset hYsB (subset_sdiff.2 ⟨hBC, hVB.symm⟩)
        rw [ite_eq_left hYC, ite_eq_right hCB, union_eq_left.2 h]
      · rw [sdiff_eq_self_of_disjoint h]
        by_cases hYC : Y ⊂ C
        · have hYC' : Y ⊆ C := subset_of_ssubset hYC
          obtain ⟨y, hy⟩ := hYne
          have hCB : C = Y ∪ Z := by
            rcases hlam C hC (V ∪ (Y ∪ Z)) hP with h' | h' | h'
            · have hCB' : C ⊆ Y ∪ Z := fun x hx =>
                (mem_union.1 (h' hx)).resolve_left (disjoint_left.1 h hx)
              rcases hlam C hC Z hZ with h'' | h'' | h''
              · exact absurd (h'' (hYC' hy)) (disjoint_left.1 hYZ hy)
              · exact Subset.antisymm hCB' (union_subset hYC' h'')
              · exfalso
                exact not_subset_of_ssubset hYC fun x hx =>
                  (mem_union.1 (hCB' hx)).resolve_right (disjoint_left.1 h'' hx)
            · obtain ⟨v, hv⟩ := hVne
              exact absurd (h' (mem_union_left _ hv)) (disjoint_right.1 h hv)
            · exact absurd (mem_union_right V (mem_union_left Z hy)) (disjoint_left.1 h' (hYC' hy))
          rw [ite_eq_left hYC, ite_eq_left hCB, hCB]
          exact union_comm _ _
        · have hCB : C ≠ Y ∪ Z := fun e => hYC (e ▸ hYsB)
          rw [ite_eq_right hYC, ite_eq_right hCB]
  rw [pruneRegraft_of_disjoint H hVY]
  congr 1
  ext D
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [hf C hC]
    split_ifs with h
    · exact ⟨hPB, hP⟩
    · exact ⟨h, hC⟩
  · rintro ⟨hDB, hD⟩
    exact ⟨D, hD, by rw [hf D hD, ite_eq_right hDB]⟩

/-! ### The score change -/

/-- **The triplets moved by one prune and regraft.** Let $H$ be a hierarchy on a finite set $S$ of
taxa from a linearly ordered type (a family of nonempty subsets of $S$ containing $S$ and every
singleton, any two members nested or disjoint), and let $V$, $Y$, $Z$ be pairwise disjoint members
of $H$ such that $Y \cup Z$ and $V \cup Y \cup Z$ are members of $H$ too. Let $H'$ be obtained from
$H$ by pruning the subtree with leaf set $V$ and regrafting it above the vertex with cluster $Y$
(clusters inside $V$ are kept, every other cluster $C$ becomes $C \cup V$ when $Y \subsetneq C
\setminus V$ and $C \setminus V$ otherwise, and $V \cup Y$ is added). Then $\mathrm{Tr}(H') =
(\mathrm{Tr}(H) \setminus YZ|V) \cup VY|Z$, where $\mathrm{Tr}(G)$ is the set of triplets $ab|c$ on
three leaves of $G$ that $G$ displays (some member of $G$ contains $a$ and $b$ but not $c$), and
$AB|C$ is the set of triplets $ab|c$ with $a \in A$, $b \in B$ and $c \in C$.

Source: [H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree
of life* (Lemma 1, Eq. (1))][lin2009triplet], which is stated there for a rooted fully binary
tree and an immediate triplet $yz \bowtie v$; the statement for hierarchies is derived here. -/
theorem displayedTriplets_pruneRegraft [LinearOrder α] {S : Finset α} {H : Finset (Finset α)}
    (hH : IsHierarchy S H) {V Y Z : Finset α} (hV : V ∈ H) (hY : Y ∈ H) (hZ : Z ∈ H)
    (hB : Y ∪ Z ∈ H) (hP : V ∪ (Y ∪ Z) ∈ H) (hVY : Disjoint V Y) (hVZ : Disjoint V Z)
    (hYZ : Disjoint Y Z) :
    displayedTriplets (pruneRegraft H V Y) =
      (displayedTriplets H \ tripletBlock Y Z V) ∪ tripletBlock V Y Z := by
  have hlam := hH.2.2.2
  have hne : ∀ C ∈ H, C.Nonempty := fun C hC => (hH.2.1 C hC).1
  rw [pruneRegraft_eq_moveDown hlam hV hZ hB hP (hne V hV) (hne Y hY) (hne Z hZ) hVY hVZ hYZ]
  exact displayedTriplets_moveDown hlam hV hY hZ hP (hne V hV) (hne Y hY) (hne Z hZ) hVY hVZ
    hYZ

private theorem card_inter_tripletBlock [LinearOrder α] (X : Finset (α × α × α)) {A B C : Finset α}
    (hAB : Disjoint A B) :
    (X ∩ tripletBlock A B C).card =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if (min a b, max a b, c) ∈ X then 1 else 0 := by
  have hinj : Set.InjOn (fun p : α × α × α => (min p.1 p.2.1, max p.1 p.2.1, p.2.2))
      ((A ×ˢ B ×ˢ C : Finset (α × α × α)) : Set (α × α × α)) := by
    rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hp'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have hx : x ≠ y' := fun e => disjoint_left.1 hAB hp.1 (e ▸ hp'.2.1)
    have hx' : x' ≠ y := fun e => disjoint_left.1 hAB hp'.1 (e ▸ hp.2.1)
    rcases le_total x y with hxy | hxy <;> rcases le_total x' y' with hxy' | hxy'
    · rw [min_eq_left hxy, min_eq_left hxy'] at h1
      rw [max_eq_right hxy, max_eq_right hxy'] at h2
      exact ⟨h1, h2, h3⟩
    · rw [min_eq_left hxy, min_eq_right hxy'] at h1
      exact absurd h1 hx
    · rw [min_eq_right hxy, min_eq_left hxy'] at h1
      exact absurd h1.symm hx'
    · rw [min_eq_right hxy, min_eq_right hxy'] at h1
      rw [max_eq_left hxy, max_eq_left hxy'] at h2
      exact ⟨h2, h1, h3⟩
  rw [inter_comm, tripletBlock, ← filter_mem_eq_inter, filter_image,
    card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _))), card_filter,
    sum_product]
  exact sum_congr rfl fun a _ => sum_product _ _ _

private theorem sum_card_inter_tripletBlock [LinearOrder α] (P : ι → Finset (Finset α))
    {A B C : Finset α}
    (hAB : Disjoint A B) :
    ∑ i, (displayedTriplets (P i) ∩ tripletBlock A B C).card = tripletSum P A B C := by
  simp only [card_inter_tripletBlock _ hAB, tripletSum, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

/-- **Score change of one prune and regraft.** Let $P = (P_i)_{i \in \iota}$ be a finite family of
cluster systems on taxa from a linearly ordered type (the input trees), $H$ a hierarchy on a finite
set $S$ of taxa (a family of nonempty subsets of $S$ containing $S$ and every singleton, any two
members nested or disjoint), and $V$, $Y$, $Z$ pairwise disjoint members of $H$ such that $Y \cup Z$
and $V \cup Y \cup Z$ are members of $H$ too. Let $H'$ be obtained from $H$ by pruning the subtree
with leaf set $V$ and regrafting it above the vertex with cluster $Y$ (clusters inside $V$ are kept,
every other cluster $C$ becomes $C \cup V$ when $Y \subsetneq C \setminus V$ and $C \setminus V$
otherwise, and $V \cup Y$ is added). Then $S(P, H') - S(P, H) = \sigma_P(VY|Z) - \sigma_P(YZ|V)$,
where $S(P, G) = \sum_i |\mathrm{Tr}(P_i) \cap \mathrm{Tr}(G)|$ is the triplet supertree score,
$\mathrm{Tr}(G)$ is the set of triplets $ab|c$ on three leaves of $G$ that $G$ displays (some member
of $G$ contains $a$ and $b$ but not $c$), and $\sigma_P(AB|C)$ is the sum, over $a \in A$, $b \in B$
and $c \in C$, of the number of indices $i$ with $ab|c \in \mathrm{Tr}(P_i)$.

Source: [H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree
of life* (Lemma 2, Eq. (2))][lin2009triplet], which is stated there for rooted fully binary trees,
a supertree whose leaf set is the union of the leaf sets of the input trees, and an immediate
triplet $yz \bowtie v$; the statement for hierarchies and any finite family of cluster systems is
derived here. -/
theorem supertreeTripletScore_pruneRegraft_sub [LinearOrder α] (P : ι → Finset (Finset α))
    {S : Finset α}
    {H : Finset (Finset α)} (hH : IsHierarchy S H) {V Y Z : Finset α} (hV : V ∈ H)
    (hY : Y ∈ H) (hZ : Z ∈ H) (hB : Y ∪ Z ∈ H) (hP : V ∪ (Y ∪ Z) ∈ H) (hVY : Disjoint V Y)
    (hVZ : Disjoint V Z) (hYZ : Disjoint Y Z) :
    (supertreeTripletScore P (pruneRegraft H V Y) : ℤ) - supertreeTripletScore P H =
      tripletSum P V Y Z - tripletSum P Y Z V := by
  have hlam := hH.2.2.2
  have hne : ∀ C ∈ H, C.Nonempty := fun C hC => (hH.2.1 C hC).1
  have hVB : Disjoint V (Y ∪ Z) := disjoint_union_right.2 ⟨hVY, hVZ⟩
  have hsub : tripletBlock Y Z V ⊆ displayedTriplets H := by
    rintro ⟨a, b, c⟩ h
    obtain ⟨hab, hcV, hyz⟩ := (mem_tripletBlock_of_disjoint hYZ).1 h
    refine mem_displayedTriplets.2 ⟨hab, mem_sup.2 ⟨V, hV, hcV⟩, Y ∪ Z, hB, ?_, ?_,
      fun h' => disjoint_left.1 hVB hcV h'⟩
    · rcases hyz with ⟨ha, -⟩ | ⟨ha, -⟩
      · exact mem_union_left _ ha
      · exact mem_union_right _ ha
    · rcases hyz with ⟨-, hb⟩ | ⟨-, hb⟩
      · exact mem_union_right _ hb
      · exact mem_union_left _ hb
  have hdis : Disjoint (tripletBlock V Y Z) (displayedTriplets H) := by
    rw [disjoint_left]
    rintro ⟨a, b, c⟩ h h'
    obtain ⟨-, hcZ, hvy⟩ := (mem_tripletBlock_of_disjoint hVY).1 h
    obtain ⟨-, -, C, hC, ha, hb, hcC⟩ := mem_displayedTriplets.1 h'
    have hYC : Y ⊆ C := by
      rcases hvy with ⟨haV, hbY⟩ | ⟨haY, hbV⟩
      · exact subset_of_mem_of_mem (hlam C hC Y hY) hVY.symm hbY hb haV ha
      · exact subset_of_mem_of_mem (hlam C hC Y hY) hVY.symm haY ha hbV hb
    have hVC : V ⊆ C := by
      rcases hvy with ⟨haV, hbY⟩ | ⟨haY, hbV⟩
      · exact subset_of_mem_of_mem (hlam C hC V hV) hVY haV ha hbY hb
      · exact subset_of_mem_of_mem (hlam C hC V hV) hVY hbV hb haY ha
    obtain ⟨v, hv⟩ := hne V hV
    obtain ⟨y, hy⟩ := hne Y hY
    rcases hlam C hC (Y ∪ Z) hB with h1 | h1 | h1
    · exact disjoint_left.1 hVB hv (h1 (hVC hv))
    · exact hcC (h1 (mem_union_right Y hcZ))
    · exact disjoint_left.1 h1 (hYC hy) (mem_union_left Z hy)
  unfold supertreeTripletScore
  rw [displayedTriplets_pruneRegraft hH hV hY hZ hB hP hVY hVZ hYZ,
    ← sum_card_inter_tripletBlock P hVY, ← sum_card_inter_tripletBlock P hYZ]
  push_cast
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (displayedTriplets (P i) ∩
      ((displayedTriplets H \ tripletBlock Y Z V) ∪ tripletBlock V Y Z)).card =
      (displayedTriplets (P i) ∩ (displayedTriplets H \ tripletBlock Y Z V)).card +
        (displayedTriplets (P i) ∩ tripletBlock V Y Z).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact hdis.symm.mono (inter_subset_right.trans sdiff_subset) inter_subset_right
  have h2 : (displayedTriplets (P i) ∩ displayedTriplets H).card =
      (displayedTriplets (P i) ∩ (displayedTriplets H \ tripletBlock Y Z V)).card +
        (displayedTriplets (P i) ∩ tripletBlock Y Z V).card := by
    conv_lhs => rw [← sdiff_union_of_subset hsub]
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact disjoint_sdiff_self_left.mono inter_subset_right inter_subset_right
  rw [h1, h2]
  push_cast
  ring

/-! ### Prune and regraft keeps a rooted tree -/

/-- The cluster that replaces `C` when the subtree with leaf set `V` is pruned and regrafted above
the vertex with cluster `Y`, for `Y` disjoint from `V`. -/
private def regraftCluster [DecidableEq α] (V Y C : Finset α) : Finset α :=
  if C ⊆ V then C else if Y ⊂ C \ V then C ∪ V else C \ V

private theorem pruneRegraft_eq_image [DecidableEq α] (H : Finset (Finset α)) {V Y : Finset α}
    (hVY : Disjoint V Y) : pruneRegraft H V Y = insert (V ∪ Y) (H.image (regraftCluster V Y)) := by
  rw [pruneRegraft_of_disjoint H hVY]
  rfl

private theorem regraftCluster_of_subset [DecidableEq α] {V Y C : Finset α} (h : C ⊆ V) :
    regraftCluster V Y C = C := ite_eq_left h

private theorem regraftCluster_of_ssubset [DecidableEq α] {V Y C : Finset α} (h : ¬C ⊆ V)
    (hY : Y ⊂ C \ V) :
    regraftCluster V Y C = C ∪ V := by
  unfold regraftCluster
  rw [ite_eq_right h, ite_eq_left hY]

private theorem regraftCluster_of_not_ssubset [DecidableEq α] {V Y C : Finset α} (h : ¬C ⊆ V)
    (hY : ¬Y ⊂ C \ V) : regraftCluster V Y C = C \ V := by
  unfold regraftCluster
  rw [ite_eq_right h, ite_eq_right hY]

private theorem regraftCluster_subset [DecidableEq α]
    (V Y C : Finset α) : regraftCluster V Y C ⊆ C ∪ V := by
  by_cases h : C ⊆ V
  · rw [regraftCluster_of_subset h]; exact subset_union_left
  · by_cases hY : Y ⊂ C \ V
    · rw [regraftCluster_of_ssubset h hY]
    · rw [regraftCluster_of_not_ssubset h hY]; exact sdiff_subset.trans subset_union_left

private theorem sdiff_subset_regraftCluster [DecidableEq α] {V Y C : Finset α} (h : ¬C ⊆ V) :
    C \ V ⊆ regraftCluster V Y C := by
  by_cases hY : Y ⊂ C \ V
  · rw [regraftCluster_of_ssubset h hY]; exact sdiff_subset.trans subset_union_left
  · rw [regraftCluster_of_not_ssubset h hY]

/-- **Prune and regraft keeps a rooted tree.** Let $H$ be a hierarchy on a finite set $S$ of taxa
(a family of nonempty subsets of $S$ containing $S$ and every singleton, any two members nested or
disjoint), and let $V$ and $Y$ be disjoint members of $H$. Pruning the subtree with leaf set $V$
and regrafting it above the vertex with cluster $Y$ (clusters inside $V$ are kept, every other
cluster $C$ becomes $C \cup V$ when $Y \subsetneq C \setminus V$ and $C \setminus V$ otherwise,
and $V \cup Y$ is added) gives a hierarchy on $S$.

Source: derived here. -/
theorem isHierarchy_pruneRegraft [DecidableEq α] {S : Finset α} {H : Finset (Finset α)}
    (hH : IsHierarchy S H)
    {V Y : Finset α} (hV : V ∈ H) (hY : Y ∈ H) (hVY : Disjoint V Y) :
    IsHierarchy S (pruneRegraft H V Y) := by
  obtain ⟨hS, hsub, hsing, hlam⟩ := hH
  obtain ⟨hVne, hVS⟩ := hsub V hV
  obtain ⟨hYne, hYS⟩ := hsub Y hY
  have hYV : ¬Y ⊆ V := fun h => by
    obtain ⟨y, hy⟩ := hYne
    exact disjoint_left.1 hVY (h hy) hy
  rw [pruneRegraft_eq_image H hVY]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the root cluster
    have hSV : ¬S ⊆ V := fun h => hYV (hYS.trans h)
    have hYSV : Y ⊆ S \ V := subset_sdiff.2 ⟨hYS, hVY.symm⟩
    by_cases hY' : Y ⊂ S \ V
    · refine mem_insert_of_mem (mem_image.2 ⟨S, hS, ?_⟩)
      rw [regraftCluster_of_ssubset hSV hY', union_eq_left.2 hVS]
    · have hYeq : Y = S \ V := by
        by_contra hne
        exact hY' (Finset.ssubset_iff_subset_ne.2 ⟨hYSV, hne⟩)
      have : V ∪ Y = S := by rw [hYeq, union_sdiff_of_subset hVS]
      rw [← this]
      exact mem_insert_self _ _
  · -- members are nonempty subsets of `S`
    intro D hD
    rcases mem_insert.1 hD with rfl | hD
    · exact ⟨hYne.mono subset_union_right, union_subset hVS hYS⟩
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hD
      obtain ⟨hCne, hCS⟩ := hsub C hC
      refine ⟨?_, (regraftCluster_subset V Y C).trans (union_subset hCS hVS)⟩
      by_cases h : C ⊆ V
      · rw [regraftCluster_of_subset h]; exact hCne
      · exact (sdiff_nonempty.2 h).mono (sdiff_subset_regraftCluster h)
  · -- singletons
    intro x hx
    refine mem_insert_of_mem (mem_image.2 ⟨{x}, hsing x hx, ?_⟩)
    by_cases h : ({x} : Finset α) ⊆ V
    · exact regraftCluster_of_subset h
    · have hxV : x ∉ V := fun hxV => h (singleton_subset_iff.2 hxV)
      have hYx : ¬Y ⊂ {x} \ V := by
        rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hxV)]
        intro hlt
        obtain ⟨y, hy⟩ := hYne
        have hyx : y = x := mem_singleton.1 ((subset_of_ssubset hlt) hy)
        exact not_subset_of_ssubset hlt (singleton_subset_iff.2 (hyx ▸ hy))
      rw [regraftCluster_of_not_ssubset h hYx,
        sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hxV)]
  · -- any two members are nested or disjoint
    -- the new cluster `V ∪ Y` against the image of a cluster
    have hN : ∀ C ∈ H, regraftCluster V Y C ⊆ V ∪ Y ∨ V ∪ Y ⊆ regraftCluster V Y C ∨
        Disjoint (regraftCluster V Y C) (V ∪ Y) := by
      intro C hC
      by_cases h : C ⊆ V
      · rw [regraftCluster_of_subset h]
        exact Or.inl (h.trans subset_union_left)
      · rcases hlam C hC Y hY with h' | h' | h'
        · have hYC : ¬Y ⊂ C \ V := fun hlt =>
            not_subset_of_ssubset hlt (sdiff_subset.trans h')
          rw [regraftCluster_of_not_ssubset h hYC]
          exact Or.inl (sdiff_subset.trans (h'.trans subset_union_right))
        · by_cases hYC : Y ⊂ C \ V
          · rw [regraftCluster_of_ssubset h hYC]
            exact Or.inr (Or.inl (union_subset subset_union_right (h'.trans subset_union_left)))
          · have hYeq : Y = C \ V := by
              by_contra hne
              exact hYC (Finset.ssubset_iff_subset_ne.2 ⟨subset_sdiff.2 ⟨h', hVY.symm⟩, hne⟩)
            rw [regraftCluster_of_not_ssubset h hYC, ← hYeq]
            exact Or.inl subset_union_right
        · have hYC : ¬Y ⊂ C \ V := fun hlt => by
            obtain ⟨y, hy⟩ := hYne
            exact disjoint_left.1 h' (sdiff_subset ((subset_of_ssubset hlt) hy)) hy
          rw [regraftCluster_of_not_ssubset h hYC]
          refine Or.inr (Or.inr (disjoint_union_right.2 ⟨sdiff_disjoint, ?_⟩))
          exact h'.mono_left sdiff_subset
    -- two images of clusters
    have hff : ∀ C₁ ∈ H, ∀ C₂ ∈ H, regraftCluster V Y C₁ ⊆ regraftCluster V Y C₂ ∨
        regraftCluster V Y C₂ ⊆ regraftCluster V Y C₁ ∨
        Disjoint (regraftCluster V Y C₁) (regraftCluster V Y C₂) := by
      -- the image of a cluster inside `V` against the image of one that is not
      have hin : ∀ C₁ C₂ : Finset α, C₁ ⊆ V → ¬C₂ ⊆ V →
          regraftCluster V Y C₁ ⊆ regraftCluster V Y C₂ ∨
          Disjoint (regraftCluster V Y C₁) (regraftCluster V Y C₂) := by
        intro C₁ C₂ h₁ h₂
        rw [regraftCluster_of_subset h₁]
        by_cases hY₂ : Y ⊂ C₂ \ V
        · rw [regraftCluster_of_ssubset h₂ hY₂]
          exact Or.inl (h₁.trans subset_union_right)
        · rw [regraftCluster_of_not_ssubset h₂ hY₂]
          exact Or.inr (disjoint_sdiff.mono_left h₁)
      -- the images of two clusters not inside `V`, the first inside the second
      have hle : ∀ C₁ C₂ : Finset α, ¬C₁ ⊆ V → ¬C₂ ⊆ V → C₁ ⊆ C₂ →
          regraftCluster V Y C₁ ⊆ regraftCluster V Y C₂ := by
        intro C₁ C₂ h₁ h₂ h
        have hd : C₁ \ V ⊆ C₂ \ V := sdiff_subset_sdiff h subset_rfl
        by_cases hY₁ : Y ⊂ C₁ \ V
        · rw [regraftCluster_of_ssubset h₁ hY₁,
            regraftCluster_of_ssubset h₂ (Finset.ssubset_of_ssubset_of_subset hY₁ hd)]
          exact union_subset_union h subset_rfl
        · rw [regraftCluster_of_not_ssubset h₁ hY₁]
          exact hd.trans (sdiff_subset_regraftCluster h₂)
      intro C₁ hC₁ C₂ hC₂
      by_cases h₁ : C₁ ⊆ V <;> by_cases h₂ : C₂ ⊆ V
      · rw [regraftCluster_of_subset h₁, regraftCluster_of_subset h₂]
        exact hlam C₁ hC₁ C₂ hC₂
      · rcases hin C₁ C₂ h₁ h₂ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rcases hin C₂ C₁ h₂ h₁ with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.symm)
      · rcases hlam C₁ hC₁ C₂ hC₂ with h | h | h
        · exact Or.inl (hle C₁ C₂ h₁ h₂ h)
        · exact Or.inr (Or.inl (hle C₂ C₁ h₂ h₁ h))
        · refine Or.inr (Or.inr ?_)
          by_cases hY₁ : Y ⊂ C₁ \ V
          · by_cases hY₂ : Y ⊂ C₂ \ V
            · exfalso
              obtain ⟨y, hy⟩ := hYne
              exact disjoint_left.1 h (sdiff_subset ((subset_of_ssubset hY₁) hy))
                (sdiff_subset ((subset_of_ssubset hY₂) hy))
            · rw [regraftCluster_of_not_ssubset h₂ hY₂]
              refine Disjoint.mono_left (regraftCluster_subset V Y C₁) ?_
              exact disjoint_union_left.2 ⟨h.mono_right sdiff_subset, disjoint_sdiff⟩
          · rw [regraftCluster_of_not_ssubset h₁ hY₁]
            refine Disjoint.mono_right (regraftCluster_subset V Y C₂) ?_
            exact disjoint_union_right.2 ⟨h.mono_left sdiff_subset, sdiff_disjoint⟩
    intro D₁ hD₁ D₂ hD₂
    rcases mem_insert.1 hD₁ with rfl | hD₁ <;> rcases mem_insert.1 hD₂ with rfl | hD₂
    · exact Or.inl subset_rfl
    · obtain ⟨C₂, hC₂, rfl⟩ := mem_image.1 hD₂
      rcases hN C₂ hC₂ with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · obtain ⟨C₁, hC₁, rfl⟩ := mem_image.1 hD₁
      exact hN C₁ hC₁
    · obtain ⟨C₁, hC₁, rfl⟩ := mem_image.1 hD₁
      obtain ⟨C₂, hC₂, rfl⟩ := mem_image.1 hD₂
      exact hff C₁ hC₁ C₂ hC₂

/-! ### Regrafting above a vertex or above one of its two children -/

private theorem regraftCluster_regraftCluster [DecidableEq α] (V B Y C : Finset α) :
    regraftCluster V Y (regraftCluster V B C) = regraftCluster V Y C := by
  by_cases hC : C ⊆ V
  · rw [regraftCluster_of_subset hC]
  · have key : ∀ D : Finset α, ¬D ⊆ V → D \ V = C \ V → D ∪ V = C ∪ V →
        regraftCluster V Y D = regraftCluster V Y C := by
      intro D hD h₁ h₂
      unfold regraftCluster
      rw [ite_eq_right hD, ite_eq_right hC, h₁, h₂]
    have hCV : ¬C \ V ⊆ V := fun h => hC fun x hx => by
      by_contra hxV
      exact hxV (h (mem_sdiff.2 ⟨hx, hxV⟩))
    by_cases hB : B ⊂ C \ V
    · rw [regraftCluster_of_ssubset hC hB]
      exact key _ (fun h => hC (subset_union_left.trans h)) (union_sdiff_right C V)
        (by rw [union_assoc, union_self])
    · rw [regraftCluster_of_not_ssubset hC hB]
      exact key _ hCV sdiff_idem sdiff_union_self_eq_union

private theorem pruneRegraft_pruneRegraft [DecidableEq α] {H : Finset (Finset α)} {V B Y : Finset α}
    (hB : B ∈ H) (hYB : Y ⊂ B) (hVB : Disjoint V B) (hBne : B.Nonempty) :
    pruneRegraft (pruneRegraft H V B) V Y = pruneRegraft H V Y := by
  have hBV : ¬B ⊆ V := fun h => by
    obtain ⟨x, hx⟩ := hBne
    exact disjoint_left.1 hVB (h hx) hx
  have hVY : Disjoint V Y := hVB.mono_right (subset_of_ssubset hYB)
  rw [pruneRegraft_eq_image _ hVY, pruneRegraft_eq_image H hVB, pruneRegraft_eq_image H hVY,
    image_insert, image_image]
  have hcomp : regraftCluster V Y ∘ regraftCluster V B = regraftCluster V Y :=
    funext fun C => regraftCluster_regraftCluster V B Y C
  rw [hcomp]
  congr 1
  refine insert_eq_of_mem (mem_image.2 ⟨B, hB, ?_⟩)
  have hVBV : ¬V ∪ B ⊆ V := fun h => hBV (subset_union_right.trans h)
  have hsd : (V ∪ B) \ V = B := by
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hVB.symm]
  rw [regraftCluster_of_ssubset hBV (by rwa [sdiff_eq_self_of_disjoint hVB.symm]),
    regraftCluster_of_ssubset hVBV (by rwa [hsd])]
  ext x
  simp only [mem_union]
  tauto

/-- **Score change between regrafting above a vertex and above its child.** Let $P = (P_i)_{i \in
\iota}$ be a finite family of cluster systems on taxa from a linearly ordered type (the input
trees), $H$ a hierarchy on a finite set $S$ of taxa (a family of nonempty subsets of $S$ containing
$S$ and every singleton, any two members nested or disjoint), and $V$, $Y$, $Z$ pairwise disjoint
members of $H$ such that $Y \cup Z$ is a member of $H$ too. Let $H_1$ and $H_2$ be obtained from $H$
by pruning the subtree with leaf set $V$ and regrafting it above the vertex with cluster $Y \cup Z$
and above the vertex with cluster $Y$ respectively (in both, for the target cluster $W$, clusters
inside $V$ are kept, every other cluster $C$ becomes $C \cup V$ when $W \subsetneq C \setminus V$
and $C \setminus V$ otherwise, and $V \cup W$ is added). Then $S(P, H_2) - S(P, H_1) =
\sigma_P(VY|Z) - \sigma_P(YZ|V)$, where $S(P, G) = \sum_i |\mathrm{Tr}(P_i) \cap \mathrm{Tr}(G)|$ is
the triplet supertree score, $\mathrm{Tr}(G)$ is the set of triplets $ab|c$ on three leaves of $G$
that $G$ displays (some member of $G$ contains $a$ and $b$ but not $c$), and $\sigma_P(AB|C)$ is the
sum, over $a \in A$, $b \in B$ and $c \in C$, of the number of indices $i$ with $ab|c \in
\mathrm{Tr}(P_i)$.

Source: [H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree
of life* (Lemma 3, Eq. (3))][lin2009triplet], which is stated there for rooted fully binary trees,
a supertree whose leaf set is the union of the leaf sets of the input trees, a vertex $b$ with
children $y$ and $z$, and a vertex $v$ that is neither a descendant nor an ancestor of $b$; the
statement for hierarchies and any finite family of cluster systems is derived here. -/
theorem supertreeTripletScore_pruneRegraft_sub_pruneRegraft [LinearOrder α]
    (P : ι → Finset (Finset α))
    {S : Finset α} {H : Finset (Finset α)} (hH : IsHierarchy S H) {V Y Z : Finset α}
    (hV : V ∈ H) (hY : Y ∈ H) (hZ : Z ∈ H) (hB : Y ∪ Z ∈ H) (hVY : Disjoint V Y)
    (hVZ : Disjoint V Z) (hYZ : Disjoint Y Z) :
    (supertreeTripletScore P (pruneRegraft H V Y) : ℤ) -
        supertreeTripletScore P (pruneRegraft H V (Y ∪ Z)) =
      tripletSum P V Y Z - tripletSum P Y Z V := by
  have hne : ∀ C ∈ H, C.Nonempty := fun C hC => (hH.2.1 C hC).1
  have hVB : Disjoint V (Y ∪ Z) := disjoint_union_right.2 ⟨hVY, hVZ⟩
  have hYsB : Y ⊂ Y ∪ Z :=
    Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, ne_union_left (hne Z hZ) hYZ⟩
  have hZsB : Z ⊂ Y ∪ Z := by
    rw [union_comm]
    exact Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, ne_union_left (hne Y hY) hYZ.symm⟩
  have hnotV : ∀ C ∈ H, Disjoint V C → ¬C ⊆ V := fun C hC hd h => by
    obtain ⟨x, hx⟩ := hne C hC
    exact disjoint_left.1 hd (h hx) hx
  -- a member of `H` disjoint from `V` and not strictly containing `Y ∪ Z` stays
  have hkeep : ∀ C ∈ H, Disjoint V C → ¬Y ∪ Z ⊂ C → C ∈ pruneRegraft H V (Y ∪ Z) := by
    intro C hC hd hlt
    rw [pruneRegraft_eq_image H hVB]
    refine mem_insert_of_mem (mem_image.2 ⟨C, hC, ?_⟩)
    have hsd : C \ V = C := sdiff_eq_self_of_disjoint hd.symm
    rw [regraftCluster_of_not_ssubset (hnotV C hC hd) (by rwa [hsd]), hsd]
  have hH₁ := isHierarchy_pruneRegraft hH hV hB hVB
  have hV₁ : V ∈ pruneRegraft H V (Y ∪ Z) := by
    rw [pruneRegraft_eq_image H hVB]
    exact mem_insert_of_mem (mem_image.2 ⟨V, hV, regraftCluster_of_subset subset_rfl⟩)
  have hY₁ := hkeep Y hY hVY fun h => not_subset_of_ssubset h hYsB.subset
  have hZ₁ := hkeep Z hZ hVZ fun h => not_subset_of_ssubset h hZsB.subset
  have hB₁ := hkeep (Y ∪ Z) hB hVB fun h => _root_.ssubset_irrefl _ h
  rw [← pruneRegraft_pruneRegraft hB hYsB hVB (hne _ hB)]
  exact supertreeTripletScore_pruneRegraft_sub P hH₁ hV₁ hY₁ hZ₁ hB₁ (mem_insert_self _ _) hVY
    hVZ hYZ

/-! ### Binary trees and immediate triplets -/

private theorem eq_or_eq_of_mem_childClusters [DecidableEq α] {H : Finset (Finset α)}
    (hlam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) {B Y D₁ D₂ : Finset α}
    (hY : Y ∈ childClusters H B) (h₁ : D₁ ∈ H) (h₂ : D₂ ∈ H) (hne₁ : D₁.Nonempty)
    (hne₂ : D₂.Nonempty) (hd : Disjoint D₁ D₂) (hu : D₁ ∪ D₂ = B) : Y = D₁ ∨ Y = D₂ := by
  simp only [childClusters, mem_filter] at hY
  obtain ⟨hYH, hYB, hmin⟩ := hY
  have key : ∀ D ∈ H, D ⊆ B → D ≠ B → Y ⊆ D → Y = D := by
    intro D hD hDB hDB' hYD
    by_contra hne
    exact hmin D hD (Finset.ssubset_iff_subset_ne.2 ⟨hYD, hne⟩)
      (Finset.ssubset_iff_subset_ne.2 ⟨hDB, hDB'⟩)
  have h₁B : D₁ ⊆ B := by rw [← hu]; exact subset_union_left
  have h₂B : D₂ ⊆ B := by rw [← hu]; exact subset_union_right
  have h₁ne : D₁ ≠ B := by
    intro e
    obtain ⟨x, hx⟩ := hne₂
    exact disjoint_right.1 hd hx (by rw [e]; exact h₂B hx)
  have h₂ne : D₂ ≠ B := by
    intro e
    obtain ⟨x, hx⟩ := hne₁
    exact disjoint_left.1 hd hx (by rw [e]; exact h₁B hx)
  have hYsub : ∀ x ∈ Y, x ∈ D₁ ∪ D₂ := fun x hx => by
    rw [hu]; exact (subset_of_ssubset hYB) hx
  rcases hlam Y hYH D₁ h₁ with h | h | h
  · exact Or.inl (key D₁ h₁ h₁B h₁ne h)
  · rcases hlam Y hYH D₂ h₂ with h' | h' | h'
    · obtain ⟨x, hx⟩ := hne₁
      exact absurd (h' (h hx)) (disjoint_left.1 hd hx)
    · exfalso
      exact not_subset_of_ssubset hYB (by rw [← hu]; exact union_subset h h')
    · refine Or.inl (Subset.antisymm (fun x hx => ?_) h)
      exact (mem_union.1 (hYsub x hx)).resolve_right (disjoint_left.1 h' hx)
  · refine Or.inr (key D₂ h₂ h₂B h₂ne fun x hx => ?_)
    exact (mem_union.1 (hYsub x hx)).resolve_left (disjoint_left.1 h hx)

private theorem union_eq_of_mem_childClusters [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {B Y Z : Finset α} (hB : B ∈ H)
    (hY : Y ∈ childClusters H B) (hZ : Z ∈ childClusters H B) (hYZ : Y ≠ Z) :
    Y ∪ Z = B ∧ Disjoint Y Z := by
  obtain ⟨-, hsub, -, hlam, hsplit⟩ := hH
  have hY' := hY
  simp only [childClusters, mem_filter] at hY'
  have hcard : 1 < B.card := by
    obtain ⟨y, hy⟩ := (hsub Y hY'.1).1
    have h₁ := card_lt_card hY'.2.1
    have h₂ := card_pos.2 ⟨y, hy⟩
    omega
  obtain ⟨D₁, h₁, D₂, h₂, hd, hu⟩ := hsplit B hB hcard
  have hne₁ := (hsub D₁ h₁).1
  have hne₂ := (hsub D₂ h₂).1
  rcases eq_or_eq_of_mem_childClusters hlam hY h₁ h₂ hne₁ hne₂ hd hu with rfl | rfl <;>
    rcases eq_or_eq_of_mem_childClusters hlam hZ h₁ h₂ hne₁ hne₂ hd hu with rfl | rfl
  · exact absurd rfl hYZ
  · exact ⟨hu, hd⟩
  · exact ⟨by rw [union_comm]; exact hu, hd.symm⟩
  · exact absurd rfl hYZ

/-- **Score change of one prune and regraft for binary trees.** Let $P = (P_i)_{i \in \iota}$ be a
finite family of cluster systems on taxa from a linearly ordered type (the input trees) and $H$ a
binary hierarchy on a finite set $S$ of taxa (the cluster system of a rooted binary tree on $S$: a
family of nonempty subsets of $S$ containing $S$ and every singleton, any two members nested or
disjoint, every member with at least two elements the union of two disjoint members). Let $yz
\bowtie v$ be an immediate triplet of $H$: for some member $A$ of $H$ and some child $B$ of $A$, the
sets $Y \ne Z$ are both children of $B$ and $V \ne B$ is a child of $A$ (a child of a member $C$ of
$H$ is a member $D \subsetneq C$ of $H$ with no member of $H$ strictly between them). Let $H'$ be
obtained from $H$ by pruning the subtree with leaf set $V$ and regrafting it above the vertex with
cluster $Y$ (clusters inside $V$ are kept, every other cluster $C$ becomes $C \cup V$ when $Y
\subsetneq C \setminus V$ and $C \setminus V$ otherwise, and $V \cup Y$ is added). Then $S(P, H') -
S(P, H) = \sigma_P(VY|Z) - \sigma_P(YZ|V)$, where $S(P, G) = \sum_i |\mathrm{Tr}(P_i) \cap
\mathrm{Tr}(G)|$ is the triplet supertree score, $\mathrm{Tr}(G)$ is the set of triplets $ab|c$ on
three leaves of $G$ that $G$ displays (some member of $G$ contains $a$ and $b$ but not $c$), and
$\sigma_P(AB|C)$ is the sum, over $a \in A$, $b \in B$ and $c \in C$, of the number of indices $i$
with $ab|c \in \mathrm{Tr}(P_i)$.

Source: [H. T. Lin, J. G. Burleigh and O. Eulenstein, *Triplet supertree heuristics for the tree
of life* (Lemma 2, Eq. (2))][lin2009triplet], which is stated there for rooted fully binary input
trees and a rooted fully binary supertree whose leaf set is the union of their leaf sets; the
statement for any finite family of cluster systems as input trees is derived here. -/
theorem supertreeTripletScore_pruneRegraft_sub_of_isBinaryHierarchy [LinearOrder α]
    (P : ι → Finset (Finset α))
    {S : Finset α} {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {V Y Z : Finset α}
    (hT : IsImmediateTriplet H Y Z V) :
    (supertreeTripletScore P (pruneRegraft H V Y) : ℤ) - supertreeTripletScore P H =
      tripletSum P V Y Z - tripletSum P Y Z V := by
  obtain ⟨A, hA, B, hBc, hYc, hZc, hYZ, hVc, hBV⟩ := hT
  have hBH : B ∈ H := (mem_filter.1 hBc).1
  obtain ⟨hBu, hYZd⟩ := union_eq_of_mem_childClusters hH hBH hYc hZc hYZ
  obtain ⟨hAu, hBVd⟩ := union_eq_of_mem_childClusters hH hA hBc hVc hBV
  subst hBu
  have hVBd : Disjoint V (Y ∪ Z) := hBVd.symm
  refine supertreeTripletScore_pruneRegraft_sub P
    (Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy hH)
    (mem_filter.1 hVc).1 (mem_filter.1 hYc).1 (mem_filter.1 hZc).1 hBH ?_
    (disjoint_union_right.1 hVBd).1 (disjoint_union_right.1 hVBd).2 hYZd
  rw [union_comm, hAu]
  exact hA

end Domains.Biology.Phylogenetics.TripletSupertreeSPR
