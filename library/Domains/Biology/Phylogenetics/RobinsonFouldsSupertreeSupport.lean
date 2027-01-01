/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.MajorityRulePlusSupertree
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# Robinson–Foulds supertrees and bipartition support

A finite family of unrooted source trees, polytomies allowed, each on its own leaf set, the leaf
sets covering the taxa `X`, is a `Phylogenetics.MajorityRulePlus.Profile`. A candidate supertree
is an unrooted binary phylogenetic tree on `X` (`UnrootedBinaryTree X`). The Robinson–Foulds
distance from a candidate `T` to a source tree `t` on the leaves `L` compares the bipartitions of
the restriction `T|_L` with those of `t`; a Robinson–Foulds supertree minimizes the total distance
to the source trees. A bipartition of a source tree supports `T` when it is the restriction of a
bipartition of `T`; the bipartition support of the family for `T` counts the supporting
bipartitions of all source trees. A binary tree of maximum support is a Robinson–Foulds supertree,
as Vachaspati and Warnow state, and conversely a Robinson–Foulds supertree has maximum support.
For a rooted binary tree on all the taxa, support equals that of an unrooted binary tree whose
bipartitions are `[C, X \ C]` for the clusters `C ≠ X` of the rooted tree. For a rooted binary
tree on any set `Y` of taxa, support is a sum over the internal nodes, each node contributing a
number that depends only on its two child clusters.

## Main definitions

* `bipartitions t`: the bipartitions of a source tree, trivial ones included.
* `bipartitionSupport`: the bipartition support of a family of source trees for an unrooted
  binary tree, stated with `Cslib.Bioinformatics.Phylogenetics.Splits.Induces`.
* `sourceRFDist`, `rfScore`, `IsRFSupertree`: the Robinson–Foulds distance to a source tree, the
  total distance to the family, and the Robinson–Foulds supertrees.
* `RootedSupports`, `rootedSupport`: support for a rooted binary tree on a set `Y` of taxa, given
  by its clusters.
* `AssignedTo`, `tripartitions`, `tripartitionSupport`: the node to which a supporting bipartition
  is assigned, the tripartitions of the internal nodes, and the support of a tripartition.

Each of these definitions has a public lemma unfolding it: `bipartitions_def` and
`mem_bipartitions`, `bipartitionSupport_def`, `sourceRFDist_def`, `rfScore_def`,
`isRFSupertree_def`, `rootedSupports_def`, `rootedSupport_def`, `assignedTo_def`,
`tripartitions_def` and `mem_tripartitions`, and `tripartitionSupport_mk`.

## Main results

* `isRFSupertree_iff_forall_bipartitionSupport_le`: a binary tree is a Robinson–Foulds supertree
  exactly when it has maximum bipartition support; Observation 1 of the source states that a tree
  of maximum support is one.
* `sourceRFDist_add_two_mul_card_supports`: `RF(T, t) + 2 · support = (2 |L(t)| - 3) + |Bip(t)|`.
* `sourceRFDist_eq_rfDist`: on a source tree with all the taxa that is itself binary, the distance
  is `Cslib.Bioinformatics.Phylogenetics.Splits.rfDist`.
* `rootedSupport_eq_bipartitionSupport` (Observation 2): for a family `H` of subsets of `X`, such
  as the clusters of a rooted binary tree on all the taxa, and an unrooted binary tree `T` on `X`
  whose bipartitions are `[C, X \ C]` for `C ∈ H`, `C ≠ X`, the rooted support for `H` on `X`
  equals the support for `T`.
* `rootedSupports_iff_exists_assignedTo` (Lemma 1): for a rooted binary tree on a set `Y` of taxa,
  a bipartition supports it exactly when it is assigned to some internal node, and that node is
  unique.
* `card_tripartitions`: a rooted binary tree has one tripartition for each internal node.
* `rootedSupport_eq_sum_tripartitionSupport` (Theorem 1): for a rooted binary tree on a set `Y` of
  taxa, support is the sum of the supports of the tripartitions of its internal nodes.

## Implementation notes

A bipartition of a source tree supports `T` when `T` induces it, in the sense of
`Cslib.Bioinformatics.Phylogenetics.Splits.Induces` (from the module on quartet support): some edge
split `B` of `T` has `L ∩ B ∈ {C, L \ C}`.

A bipartition `[A, L \ A]` of a tree with leaf set `L` is recorded by its part `A` not containing a
chosen leaf, as in `MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.clusterSet` and in
`Phylogenetics.MajorityRulePlus.InputTree`, whose anchor is that leaf. An input tree stores only
its nontrivial bipartitions; `bipartitions` adds the trivial ones, which the source counts: every
edge, pendant edges included, gives a bipartition.

The restriction `T|_L` is encoded by its bipartitions: the restrictions `[A ∩ L, B ∩ L]` of the
bipartitions `[A, B]` of `T` with both parts nonempty, as for the induced subtree of
`Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness`. The source defines `T|_L` as the tree
obtained by restricting `T` to `L` and suppressing the vertices of degree two, which has these
bipartitions; this is not proved here.

`RootedSupports` and `AssignedTo` are conditions on arbitrary sets, and `tripartitionSupport` is
defined on every unordered pair of sets. They model the support of a bipartition, its assignment
to a node and the support of a tripartition when `C` is a part of a bipartition of a source tree
(so that `C` and `L \ C` are nonempty) and `A₁`, `A₂` are the child clusters of a node, which is
how the main results use them. Outside that domain they still have values: both conditions can
hold for `C = ∅`, and an overlapping pair of sets, which defines no tripartition, can have positive
support.

A rooted binary tree on a set `Y` of taxa is encoded by its clusters, a binary hierarchy on `Y`
(`MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy`); its internal nodes are
the members with at least two elements, each the disjoint union of its two child clusters. A
tripartition `(A₁, A₂, Y \ (A₁ ∪ A₂))` of an internal node, taken up to swapping `A₁` and `A₂` as
the source does, is recorded by the unordered pair `s(A₁, A₂)` of its child clusters.

Observation 2 concerns a rooted binary tree on all the taxa (`Y = X`). Its unrooted version, the
tree obtained by suppressing the root, enters as an unrooted binary tree on `X` whose bipartitions
are `[C, X \ C]` for the clusters `C ≠ X` of the rooted tree; that suppressing the root gives these
bipartitions is not proved here.

The source defines rooted support for a source tree whose leaves all lie in `Y`, where it says that
the restriction to the leaves `L` of the source tree has one of the two parts as a clade. Lemma 1
and Theorem 1 are stated here for trees on any set `Y` of taxa, where a source tree may have
leaves outside `Y`, and `RootedSupports` also asks that the other part has a leaf in `Y`. For a
source tree whose leaves all lie in `Y`, it is the source's condition
(`rootedSupports_iff_of_subset`).

## Not covered

The source states that finding a Robinson–Foulds supertree is NP-hard and gives a dynamic program
over allowed clades with its running time (Theorems 2 and 3); neither is stated here.

## References

* [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees using
  constrained exact optimization*][vachaspati2017fastrfs]: §2 and §2.1 (Observations 1 and 2,
  Lemma 1, Definition 1 and Theorem 1).
-/

public section

set_option autoImplicit false

namespace Domains.Biology.Phylogenetics.RobinsonFouldsSupertreeSupport

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Phylogenetics.MajorityRulePlus (InputTree Profile)
open scoped symmDiff

variable {X ι : Type} [Fintype X] [DecidableEq X]

/-! ### Bipartitions of a source tree -/

/-- **Bipartitions of a source tree.** Let $X$ be a finite set of taxa and $t$ an unrooted
phylogenetic tree, polytomies allowed, with leaf set $L \subseteq X$, given by $L$, a leaf
$a \in L$ and the parts not containing $a$ of its nontrivial bipartitions (those with at least two
leaves on each side). Deleting an edge of $t$ splits $L$ into two nonempty parts, a bipartition
$[A, L \setminus A]$ of $t$. The set $\mathrm{Bip}(t)$ of all bipartitions of $t$, trivial ones
included, each recorded by its part not containing $a$: the nonempty sets
$A \subseteq L \setminus \{a\}$ that are a stored part, a single leaf, or $L \setminus \{a\}$.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2, first paragraph)][vachaspati2017fastrfs]. -/
def bipartitions (t : InputTree X) : Finset (Finset X) :=
  (t.leaves.erase t.anchor).powerset.filter fun C =>
    C.Nonempty ∧ (C ∈ t.splits ∨ C.card = 1 ∨ C = t.leaves.erase t.anchor)

-- `bipartitions t` unfolded: the nonempty subsets of the leaves other than the anchor that are a
-- stored part, a single leaf or all of them.
theorem bipartitions_def (t : InputTree X) :
    bipartitions t = (t.leaves.erase t.anchor).powerset.filter fun C =>
      C.Nonempty ∧ (C ∈ t.splits ∨ C.card = 1 ∨ C = t.leaves.erase t.anchor) := by
  rw [bipartitions]

-- Membership in `bipartitions t`, unfolded.
theorem mem_bipartitions {t : InputTree X} {C : Finset X} :
    C ∈ bipartitions t ↔ C ⊆ t.leaves.erase t.anchor ∧ C.Nonempty ∧
      (C ∈ t.splits ∨ C.card = 1 ∨ C = t.leaves.erase t.anchor) := by
  rw [bipartitions_def, mem_filter, mem_powerset]

private theorem subset_erase_of_mem_bipartitions {t : InputTree X} {C : Finset X}
    (h : C ∈ bipartitions t) : C ⊆ t.leaves.erase t.anchor :=
  mem_powerset.mp (mem_filter.mp h).1

private theorem nonempty_of_mem_bipartitions {t : InputTree X} {C : Finset X}
    (h : C ∈ bipartitions t) : C.Nonempty :=
  (mem_filter.mp h).2.1

private theorem subset_of_mem_bipartitions {t : InputTree X} {C : Finset X}
    (h : C ∈ bipartitions t) : C ⊆ t.leaves :=
  (subset_erase_of_mem_bipartitions h).trans (erase_subset _ _)

private theorem anchor_notMem_of_mem_bipartitions {t : InputTree X} {C : Finset X}
    (h : C ∈ bipartitions t) : t.anchor ∉ C := fun ha =>
  (notMem_erase t.anchor t.leaves) (subset_erase_of_mem_bipartitions h ha)

private theorem sdiff_nonempty_of_mem_bipartitions {t : InputTree X} {C : Finset X}
    (h : C ∈ bipartitions t) : (t.leaves \ C).Nonempty :=
  ⟨t.anchor, mem_sdiff.mpr ⟨t.valid.1, anchor_notMem_of_mem_bipartitions h⟩⟩

/-! ### Unrooted support and the Robinson–Foulds supertree -/

open Classical in
/-- **Bipartition support.** Let $X$ be a finite set of taxa, $(t_i)_{i \in I}$ a finite family
of unrooted phylogenetic trees (polytomies and repetitions allowed) whose leaf sets
$L(t_i) \subseteq X$ cover $X$, and $T$ an unrooted binary phylogenetic tree on $X$. The
bipartition support of the family for $T$: the number of pairs of an index $i$ and a bipartition
$[A', B']$ of $t_i$ (trivial bipartitions included) for which $T$ has a bipartition $[A, B]$ with
$A' = L(t_i) \cap A$ and $B' = L(t_i) \cap B$.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2.1, the definition before Observation
1)][vachaspati2017fastrfs]. -/
noncomputable def bipartitionSupport [Fintype ι] (P : Profile ι X) (T : UnrootedBinaryTree X) :
    ℕ :=
  ∑ i, ((bipartitions (P.tree i)).filter fun C =>
    Induces T (P.tree i).leaves {C, (P.tree i).leaves \ C}).card

-- `bipartitionSupport P T` unfolded: the induced source bipartitions, counted over the family.
open Classical in
theorem bipartitionSupport_def [Fintype ι] (P : Profile ι X) (T : UnrootedBinaryTree X) :
    bipartitionSupport P T = ∑ i, ((bipartitions (P.tree i)).filter fun C =>
      Induces T (P.tree i).leaves {C, (P.tree i).leaves \ C}).card := by
  rw [bipartitionSupport]

/-- **Robinson–Foulds distance to a source tree.** Let $X$ be a finite set of taxa, $T$ an
unrooted binary phylogenetic tree on $X$, and $t$ an unrooted phylogenetic tree, polytomies
allowed, with leaf set $L \subseteq X$. Write $T|_L$ for the tree on $L$ whose bipartitions are
the restrictions $[A \cap L, B \cap L]$ of the bipartitions $[A, B]$ of $T$ with both parts
nonempty. The distance $\mathrm{RF}(T, t) = |\mathrm{Bip}(T|_L) \,\triangle\, \mathrm{Bip}(t)|$:
the number of bipartitions of $L$, trivial ones included, that are bipartitions of exactly one of
$T|_L$ and $t$. Each bipartition is recorded by its part not containing a fixed leaf $a \in L$.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2, first two paragraphs)][vachaspati2017fastrfs], which
defines $T|_L$ by restricting $T$ to $L$ and suppressing the vertices of degree two. -/
noncomputable def sourceRFDist (T : UnrootedBinaryTree X) (t : InputTree X) : ℕ :=
  ((((clusterSet T t.anchor).image (t.leaves ∩ ·)).filter (·.Nonempty)) ∆ bipartitions t).card

-- `sourceRFDist T t` unfolded: the symmetric difference of the restricted clusters of `T` and the
-- bipartitions of `t`.
theorem sourceRFDist_def (T : UnrootedBinaryTree X) (t : InputTree X) :
    sourceRFDist T t =
      ((((clusterSet T t.anchor).image (t.leaves ∩ ·)).filter (·.Nonempty)) ∆
        bipartitions t).card := by
  rw [sourceRFDist]

/-- **Total Robinson–Foulds distance to a family of source trees.** Let $X$ be a finite set of
taxa, $\mathcal{T} = (t_i)_{i \in I}$ a finite family of unrooted phylogenetic trees (polytomies
and repetitions allowed) whose leaf sets $L(t_i) \subseteq X$ cover $X$, and $T$ an unrooted
binary phylogenetic tree on $X$. The sum
$\mathrm{RF}(T, \mathcal{T}) = \sum_i \mathrm{RF}(T, t_i)$, where
$\mathrm{RF}(T, t_i) = |\mathrm{Bip}(T|_{L(t_i)}) \,\triangle\, \mathrm{Bip}(t_i)|$ counts the
bipartitions of $L(t_i)$ in exactly one of $t_i$ and the restriction $T|_{L(t_i)}$, whose
bipartitions are the restrictions $[A \cap L(t_i), B \cap L(t_i)]$ of the bipartitions $[A, B]$ of
$T$ with both parts nonempty.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2, second paragraph)][vachaspati2017fastrfs]. -/
noncomputable def rfScore [Fintype ι] (P : Profile ι X) (T : UnrootedBinaryTree X) : ℕ :=
  ∑ i, sourceRFDist T (P.tree i)

-- `rfScore P T` unfolded: the sum of the distances to the source trees.
theorem rfScore_def [Fintype ι] (P : Profile ι X) (T : UnrootedBinaryTree X) :
    rfScore P T = ∑ i, sourceRFDist T (P.tree i) := by
  rw [rfScore]

/-- **Robinson–Foulds supertree.** Let $X$ be a finite set of taxa and
$\mathcal{T} = (t_i)_{i \in I}$ a finite family of unrooted phylogenetic trees (polytomies and
repetitions allowed) whose leaf sets $L(t_i) \subseteq X$ cover $X$. An unrooted binary
phylogenetic tree $T$ on $X$ is a Robinson–Foulds supertree of the family when it minimizes
$\mathrm{RF}(T, \mathcal{T}) = \sum_i |\mathrm{Bip}(T|_{L(t_i)}) \,\triangle\, \mathrm{Bip}(t_i)|$
over all unrooted binary phylogenetic trees on $X$, where the bipartitions of the restriction
$T|_{L(t_i)}$ are the restrictions $[A \cap L(t_i), B \cap L(t_i)]$ of the bipartitions $[A, B]$
of $T$ with both parts nonempty.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2, second paragraph)][vachaspati2017fastrfs]. -/
def IsRFSupertree [Fintype ι] (P : Profile ι X) (T : UnrootedBinaryTree X) : Prop :=
  ∀ T' : UnrootedBinaryTree X, rfScore P T ≤ rfScore P T'

-- `IsRFSupertree P T` unfolded: `T` minimizes `rfScore P`.
theorem isRFSupertree_def [Fintype ι] {P : Profile ι X} {T : UnrootedBinaryTree X} :
    IsRFSupertree P T ↔ ∀ T' : UnrootedBinaryTree X, rfScore P T ≤ rfScore P T' :=
  Iff.rfl

-- The restriction `T|_L` has `2 |L| - 3` bipartitions (none if `L` is a single leaf).
private theorem card_restrict (T : UnrootedBinaryTree X) {L : Finset X} {a : X} (ha : a ∈ L) :
    (((clusterSet T a).image (L ∩ ·)).filter (·.Nonempty)).card = 2 * L.card - 3 := by
  have hH := isBinaryHierarchy_clusterSet T a
  have himage : (clusterSet T a).image (L ∩ ·) = (clusterSet T a).image (· ∩ L.erase a) := by
    refine image_congr fun C hC => ?_
    ext x
    simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hxL, hxC⟩
      exact ⟨hxC, fun h => notMem_of_mem_clusterSet T a hC (h ▸ hxC), hxL⟩
    · rintro ⟨hxC, -, hxL⟩
      exact ⟨hxL, hxC⟩
  rw [himage]
  have hcardL : L.card = (L.erase a).card + 1 := (card_erase_add_one ha).symm
  rcases (L.erase a).eq_empty_or_nonempty with h0 | hne
  · have : ((clusterSet T a).image (· ∩ L.erase a)).filter (·.Nonempty) = ∅ := by
      refine filter_eq_empty_iff.mpr fun D hD => ?_
      obtain ⟨C, -, rfl⟩ := mem_image.mp hD
      simp [h0]
    rw [this, card_empty]
    rw [h0, card_empty] at hcardL
    omega
  · have hsub : L.erase a ⊆ univ.erase a := erase_subset_erase a (subset_univ L)
    have := IsBinaryHierarchy.card_add_one
      (isBinaryHierarchy_restrict hH hsub hne)
    omega

-- A bipartition of a source tree is induced by `T` exactly when it is a bipartition of `T|_L`.
private theorem induces_iff_mem (T : UnrootedBinaryTree X) {t : InputTree X} {C : Finset X}
    (hC : C ∈ bipartitions t) :
    Induces T t.leaves {C, t.leaves \ C} ↔
      C ∈ ((clusterSet T t.anchor).image (t.leaves ∩ ·)).filter (·.Nonempty) := by
  have hCL := subset_of_mem_bipartitions hC
  have hside : ∀ {A}, A ∈ edgeSplits T → t.leaves ∩ A = C →
      C ∈ ((clusterSet T t.anchor).image (t.leaves ∩ ·)).filter (·.Nonempty) := by
    intro A hA hAC
    have haA : t.anchor ∉ A := fun h =>
      anchor_notMem_of_mem_bipartitions hC (hAC ▸ mem_inter.mpr ⟨t.valid.1, h⟩)
    have hAc : A ∈ clusterSet T t.anchor := by
      rw [clusterSet_eq_filter]
      exact mem_filter.mpr ⟨hA, haA⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨A, hAc, hAC⟩, nonempty_of_mem_bipartitions hC⟩
  constructor
  · rintro ⟨B, hB, hBC⟩
    rcases mem_insert.mp hBC with h | h
    · exact hside hB h
    · refine hside (compl_mem_edgeSplits hB) ?_
      ext x
      simp only [mem_inter, mem_compl]
      constructor
      · rintro ⟨hxL, hxB⟩
        by_contra hxC
        exact hxB (mem_inter.mp ((mem_singleton.mp h) ▸ mem_sdiff.mpr ⟨hxL, hxC⟩ :
          x ∈ t.leaves ∩ B)).2
      · intro hxC
        refine ⟨hCL hxC, fun hxB => ?_⟩
        have : x ∈ t.leaves \ C := (mem_singleton.mp h) ▸ mem_inter.mpr ⟨hCL hxC, hxB⟩
        exact (mem_sdiff.mp this).2 hxC
  · intro h
    obtain ⟨⟨A, hA, hAC⟩, -⟩ := mem_filter.mp h |>.imp_left mem_image.mp
    exact ⟨A, mem_edgeSplits_of_mem_clusterSet hA, hAC ▸ mem_insert_self _ _⟩

open Classical in
/-- **Robinson–Foulds distance and support for one source tree.** Let $X$ be a finite set of
taxa, $T$ an unrooted binary phylogenetic tree on $X$, and $t$ an unrooted phylogenetic tree,
polytomies allowed, with leaf set $L \subseteq X$ and set of bipartitions $\mathrm{Bip}(t)$
(trivial ones included). Let $\mathrm{RF}(T, t) = |\mathrm{Bip}(T|_L) \,\triangle\,
\mathrm{Bip}(t)|$, where the bipartitions of $T|_L$ are the restrictions $[A \cap L, B \cap L]$ of
the bipartitions $[A, B]$ of $T$ with both parts nonempty, and let $\sigma$ be the number of
bipartitions $[A', B']$ of $t$ such that $T$ has a bipartition $[A, B]$ with $A' = L \cap A$ and
$B' = L \cap B$. Then
$\mathrm{RF}(T, t) + 2 \sigma = (2 |L| - 3) + |\mathrm{Bip}(t)|$, with $2 |L| - 3$ read as $0$
when $L$ is a single leaf.

Source: the ATLAS roadmap page *Robinson–Foulds supertree as maximum bipartition support*
(Expansion), which writes $\mathrm{RF}(T, t) = |\mathrm{Bip}(T|_L)| + |\mathrm{Bip}(t)| - 2 \sigma$
for a binary tree $T$; the value $2 |L| - 3$ of $|\mathrm{Bip}(T|_L)|$ is derived here. -/
theorem sourceRFDist_add_two_mul_card_supports (T : UnrootedBinaryTree X) (t : InputTree X) :
    sourceRFDist T t +
        2 * ((bipartitions t).filter fun C => Induces T t.leaves {C, t.leaves \ C}).card =
      (2 * t.leaves.card - 3) + (bipartitions t).card := by
  set R := ((clusterSet T t.anchor).image (t.leaves ∩ ·)).filter (·.Nonempty) with hR
  set B := bipartitions t with hB
  have hfilter : (B.filter fun C => Induces T t.leaves {C, t.leaves \ C}) = B ∩ R := by
    rw [← filter_mem_eq_inter]
    exact filter_congr fun C hC => induces_iff_mem T hC
  have hRcard : R.card = 2 * t.leaves.card - 3 := card_restrict T t.valid.1
  rw [hfilter, ← hRcard, sourceRFDist, ← hR, ← hB, symmDiff_def,
    card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter R B
  have h2 := card_sdiff_add_card_inter B R
  rw [inter_comm] at h1
  omega

/-- **Maximum bipartition support gives the Robinson–Foulds supertrees** (Observation 1 of
Vachaspati and Warnow). Let $X$ be a finite set of taxa and $\mathcal{T} = (t_i)_{i \in I}$ a
finite family of unrooted phylogenetic trees (polytomies and repetitions allowed) whose leaf sets
$L(t_i) \subseteq X$ cover $X$. For an unrooted binary phylogenetic tree $T$ on $X$ let
$\mathrm{RF}(T, \mathcal{T}) = \sum_i |\mathrm{Bip}(T|_{L(t_i)}) \,\triangle\,
\mathrm{Bip}(t_i)|$, where $\mathrm{Bip}$ denotes the set of bipartitions (trivial ones included)
and the bipartitions of $T|_{L(t_i)}$ are the restrictions $[A \cap L(t_i), B \cap L(t_i)]$ of the
bipartitions $[A, B]$ of $T$ with both parts nonempty; and let the bipartition support of the
family for $T$ be the number of pairs of an index $i$ and a bipartition $[A', B']$ of $t_i$ such
that $T$ has a bipartition $[A, B]$ with $A' = L(t_i) \cap A$ and $B' = L(t_i) \cap B$. Then $T$
minimizes $\mathrm{RF}(\cdot, \mathcal{T})$ over all unrooted binary phylogenetic trees on $X$ if
and only if it maximizes the bipartition support.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2.1, Observation 1)][vachaspati2017fastrfs], which states
that a binary tree of maximum support minimizes the total distance; the converse is stated on the
ATLAS roadmap page *Robinson–Foulds supertree as maximum bipartition support* (Expansion). -/
theorem isRFSupertree_iff_forall_bipartitionSupport_le [Fintype ι] (P : Profile ι X)
    (T : UnrootedBinaryTree X) :
    IsRFSupertree P T ↔
      ∀ T' : UnrootedBinaryTree X, bipartitionSupport P T' ≤ bipartitionSupport P T := by
  have key : ∀ U : UnrootedBinaryTree X, rfScore P U + 2 * bipartitionSupport P U =
      ∑ i, ((2 * (P.tree i).leaves.card - 3) + (bipartitions (P.tree i)).card) := by
    intro U
    simp only [rfScore, bipartitionSupport, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sourceRFDist_add_two_mul_card_supports U (P.tree i)
  constructor
  · intro h T'
    have := h T'
    have k1 := key T
    have k2 := key T'
    omega
  · intro h T'
    have := h T'
    have k1 := key T
    have k2 := key T'
    omega

/-- **The distance to a binary source tree on all the taxa.** Let $X$ be a finite set of taxa,
$a \in X$, and $T$, $T'$ unrooted binary phylogenetic trees on $X$. Let $t$ be an unrooted
phylogenetic tree with leaf set $X$ whose bipartitions, each recorded by its part not containing
its chosen leaf $a$, are those of $T'$. Then
$|\mathrm{Bip}(T|_X) \,\triangle\, \mathrm{Bip}(t)|$, the Robinson–Foulds distance from $T$ to
$t$ (with the bipartitions of $T|_X$ the restrictions to $X$ of those of $T$), is the
Robinson–Foulds distance between $T$ and $T'$: the number of bipartitions of exactly one of the two
trees, each counted once by its part not containing $a$.

Source: derived here. -/
theorem sourceRFDist_eq_rfDist (T T' : UnrootedBinaryTree X) (t : InputTree X)
    (hL : t.leaves = univ) (hB : bipartitions t = clusterSet T' t.anchor) :
    sourceRFDist T t = rfDist t.anchor T T' := by
  have himage : ((clusterSet T t.anchor).image (t.leaves ∩ ·)).filter (·.Nonempty) =
      clusterSet T t.anchor := by
    rw [hL]
    simp only [univ_inter, image_id']
    exact filter_true_of_mem fun C hC => ((isBinaryHierarchy_clusterSet T t.anchor).2.1 C hC).1
  rw [sourceRFDist, himage, hB, rfDist]

/-! ### Rooted support -/

omit [Fintype X] in
/-- **The rooted support condition.** Let $X$ be a finite set of taxa, $Y \subseteq X$, and $H$ a
family of subsets of $X$, such as the family of clusters (the sets of leaves below the nodes) of a
rooted binary phylogenetic tree $T$ with leaf set $Y$. For subsets $L$ and $C$ of $X$, the
condition holds when some $D \in H$ has $L \cap D = C$ and $L \setminus C$ meets $Y$, or some
$D \in H$ has $L \cap D = L \setminus C$ and $C$ meets $Y$. It is a condition on arbitrary sets
and can hold for $C = \emptyset$, where $[C, L \setminus C]$ is not a bipartition. For the leaf
set $L$ of a source tree and a part $C$ of one of its bipartitions, so that $C$ and
$L \setminus C$ are nonempty, it says that the bipartition $[C, L \setminus C]$ supports $T$: one
part is a clade of the restriction $T|_L$, the trace $L \cap D$ of a cluster $D \in H$, and the
other part has a leaf in $Y$.

Source: introduced here, for the support of a rooted tree in [P. Vachaspati and T. Warnow,
*FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization*
(§2.1, the definition after Observation 1)][vachaspati2017fastrfs], which is defined there for
source trees whose leaves all lie in $Y$, as $T|_L$ having one of the two parts as a clade. -/
def RootedSupports (Y : Finset X) (H : Finset (Finset X)) (L C : Finset X) : Prop :=
  (∃ D ∈ H, L ∩ D = C ∧ ¬Disjoint (L \ C) Y) ∨ (∃ D ∈ H, L ∩ D = L \ C ∧ ¬Disjoint C Y)

omit [Fintype X] in
/-- **Unfolding the rooted support condition.** Let $X$ be a finite set of taxa, $Y$, $L$ and $C$
subsets of $X$, and $H$ a family of subsets of $X$, such as the clusters of a rooted binary
phylogenetic tree with leaf set $Y$. The rooted support condition for $Y$, $H$, $L$ and $C$ holds
exactly when some $D \in H$ has $L \cap D = C$ and $L \setminus C$ meets $Y$, or some $D \in H$
has $L \cap D = L \setminus C$ and $C$ meets $Y$.

Source: introduced here, for the support of a rooted tree in [P. Vachaspati and T. Warnow,
*FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization*
(§2.1, the definition after Observation 1)][vachaspati2017fastrfs], which is defined there for
source trees whose leaves all lie in $Y$, as the restriction of the tree to $L$ having one of the
two parts as a clade. -/
theorem rootedSupports_def {Y : Finset X} {H : Finset (Finset X)} {L C : Finset X} :
    RootedSupports Y H L C ↔
      (∃ D ∈ H, L ∩ D = C ∧ ¬Disjoint (L \ C) Y) ∨ (∃ D ∈ H, L ∩ D = L \ C ∧ ¬Disjoint C Y) :=
  Iff.rfl

-- `RootedSupports` is decidable: it quantifies over the finite family of clusters.
omit [Fintype X] in
instance instDecidablePredRootedSupports (Y : Finset X) (H : Finset (Finset X)) (L : Finset X) :
    DecidablePred (RootedSupports Y H L) := fun _ =>
  decidable_of_iff _ rootedSupports_def.symm

-- For a source tree whose leaves all lie in `Y`, a bipartition supports a rooted tree on `Y`
-- exactly when one of its parts is the trace of a cluster: the source's condition.
theorem rootedSupports_iff_of_subset {Y : Finset X} {H : Finset (Finset X)} {t : InputTree X}
    (hL : t.leaves ⊆ Y) {C : Finset X} (hC : C ∈ bipartitions t) :
    RootedSupports Y H t.leaves C ↔
      ∃ D ∈ H, t.leaves ∩ D = C ∨ t.leaves ∩ D = t.leaves \ C := by
  constructor
  · rintro (⟨D, hD, h, -⟩ | ⟨D, hD, h, -⟩)
    · exact ⟨D, hD, Or.inl h⟩
    · exact ⟨D, hD, Or.inr h⟩
  · rintro ⟨D, hD, h | h⟩
    · obtain ⟨x, hx⟩ := sdiff_nonempty_of_mem_bipartitions hC
      exact Or.inl ⟨D, hD, h, not_disjoint_iff.mpr ⟨x, hx, hL (mem_sdiff.mp hx).1⟩⟩
    · obtain ⟨x, hx⟩ := nonempty_of_mem_bipartitions hC
      exact Or.inr ⟨D, hD, h,
        not_disjoint_iff.mpr ⟨x, hx, hL (subset_of_mem_bipartitions hC hx)⟩⟩

/-- **Bipartition support for a rooted binary tree.** Let $X$ be a finite set of taxa,
$(t_i)_{i \in I}$ a finite family of unrooted phylogenetic trees (polytomies and repetitions
allowed) whose leaf sets $L(t_i) \subseteq X$ cover $X$, $Y \subseteq X$, and $T$ a rooted binary
phylogenetic tree with leaf set $Y$, given by its family $H$ of clusters. The number of pairs of an
index $i$ and a bipartition $[A', B']$ of $t_i$ (trivial ones included) such that $A'$ or $B'$ is
the trace on $L(t_i)$ of a cluster of $T$ and the other part has a leaf in $Y$.

Source: introduced here, for the support of a rooted tree in [P. Vachaspati and T. Warnow,
*FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization*
(§2.1, the definition after Observation 1)][vachaspati2017fastrfs], which is defined there for
source trees whose leaves all lie in $Y$, as the restriction of $T$ to $L(t_i)$ having $A'$ or
$B'$ as a clade. -/
def rootedSupport [Fintype ι] (P : Profile ι X) (Y : Finset X) (H : Finset (Finset X)) : ℕ :=
  ∑ i, ((bipartitions (P.tree i)).filter (RootedSupports Y H (P.tree i).leaves)).card

-- `rootedSupport P Y H` unfolded: the rooted-supporting source bipartitions, counted over the
-- family.
theorem rootedSupport_def [Fintype ι] (P : Profile ι X) (Y : Finset X) (H : Finset (Finset X)) :
    rootedSupport P Y H =
      ∑ i, ((bipartitions (P.tree i)).filter (RootedSupports Y H (P.tree i).leaves)).card := by
  rw [rootedSupport]

/-- **Rooted and unrooted support agree** (Observation 2 of Vachaspati and Warnow). Let $X$ be a
finite set of taxa, $(t_i)_{i \in I}$ a finite family of unrooted phylogenetic trees (polytomies
and repetitions allowed) whose leaf sets $L(t_i) \subseteq X$ cover $X$, $H$ a family of subsets
of $X$, such as the clusters of a rooted binary phylogenetic tree with leaf set $X$, and $T$ an
unrooted binary phylogenetic tree on $X$ whose bipartitions are the $[C, X \setminus C]$ for
$C \in H$, $C \neq X$, such as the unrooted version of that rooted tree. Then the number of pairs
of an index $i$ and a bipartition $[A', B']$ of $t_i$ (trivial ones included) such that $A'$ or
$B'$ is the trace on $L(t_i)$ of a member of $H$ equals the number of such pairs for which $T$ has a
bipartition $[A, B]$ with $A' = L(t_i) \cap A$ and $B' = L(t_i) \cap B$.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2.1, Observation 2)][vachaspati2017fastrfs], stated there
for a rooted tree on all the taxa and its unrooted version. -/
theorem rootedSupport_eq_bipartitionSupport [Fintype ι] (P : Profile ι X)
    {H : Finset (Finset X)} {T : UnrootedBinaryTree X}
    (hT : edgeSplits T = H.erase univ ∪ (H.erase univ).image (·ᶜ)) :
    rootedSupport P univ H = bipartitionSupport P T := by
  classical
  refine sum_congr rfl fun i _ => congrArg card (filter_congr fun C hC => ?_)
  have hCL := subset_of_mem_bipartitions hC
  have hC0 := nonempty_of_mem_bipartitions hC
  have hLC := sdiff_nonempty_of_mem_bipartitions hC
  set L := (P.tree i).leaves
  have hcompl : ∀ D : Finset X, L ∩ Dᶜ = L \ (L ∩ D) := fun D => by
    ext x; simp only [mem_inter, mem_compl, mem_sdiff]; tauto
  have huniv : ∀ {s : Finset X}, s.Nonempty → ¬Disjoint s univ := fun ⟨x, hx⟩ h =>
    disjoint_left.mp h hx (mem_univ x)
  have hedge : ∀ A, A ∈ edgeSplits T ↔
      (A ≠ univ ∧ A ∈ H) ∨ ∃ D, (D ≠ univ ∧ D ∈ H) ∧ Dᶜ = A := by
    intro A
    rw [hT]
    simp only [mem_union, mem_image, mem_erase]
  unfold RootedSupports Induces
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (⟨D, hD, hDC, -⟩ | ⟨D, hD, hDC, -⟩)
    · refine ⟨D, (hedge D).mpr (Or.inl ⟨fun h => ?_, hD⟩), Or.inl hDC⟩
      subst h
      rw [inter_univ] at hDC
      obtain ⟨x, hx⟩ := hLC
      exact (mem_sdiff.mp hx).2 (hDC ▸ (mem_sdiff.mp hx).1)
    · refine ⟨D, (hedge D).mpr (Or.inl ⟨fun h => ?_, hD⟩), Or.inr hDC⟩
      subst h
      rw [inter_univ] at hDC
      obtain ⟨x, hx⟩ := hC0
      have : x ∈ L \ C := hDC ▸ hCL hx
      exact (mem_sdiff.mp this).2 hx
  · rintro ⟨B, hB, hBC | hBC⟩
    · rcases (hedge B).mp hB with ⟨-, hBH⟩ | ⟨D, ⟨-, hD⟩, rfl⟩
      · exact Or.inl ⟨B, hBH, hBC, huniv hLC⟩
      · refine Or.inr ⟨D, hD, ?_, huniv hC0⟩
        rw [← hBC, hcompl, Finset.sdiff_sdiff_eq_self inter_subset_left]
    · rcases (hedge B).mp hB with ⟨-, hBH⟩ | ⟨D, ⟨-, hD⟩, rfl⟩
      · exact Or.inr ⟨B, hBH, hBC, huniv hC0⟩
      · refine Or.inl ⟨D, hD, ?_, huniv hLC⟩
        have h2 : L ∩ D = L \ (L ∩ Dᶜ) := by
          rw [hcompl, Finset.sdiff_sdiff_eq_self inter_subset_left]
        rw [h2, hBC, Finset.sdiff_sdiff_eq_self hCL]

/-! ### Assignment to nodes and the tripartition decomposition -/

omit [Fintype X] in
/-- **The assignment condition.** Let $X$ be a finite set of taxa and $L$, $C$, $A_1$, $A_2$
subsets of $X$. The condition holds when, for one of the sets $U' \in \{C, L \setminus C\}$ with
$V'$ the other and one of the two orders of $A_1$ and $A_2$, $U' \subseteq A_1$,
$V' \cap A_1 = \emptyset$ and $V' \cap A_2 \neq \emptyset$. It is a condition on arbitrary sets
and can hold for $C = \emptyset$, where $[C, L \setminus C]$ is not a bipartition. For the leaf
set $L$ of a source tree, a part $C$ of one of its bipartitions, so that $C$ and $L \setminus C$
are nonempty, and the clusters $A_1$, $A_2$ of the two children of a node $v$ of a rooted binary
phylogenetic tree, it says that the bipartition $[C, L \setminus C]$ is assigned to $v$.

Source: introduced here, for the assignment of a bipartition to a node in [P. Vachaspati and
T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact
optimization* (§2.1, Lemma 1)][vachaspati2017fastrfs], which is stated there for the bipartitions
of the source trees and the nodes of the tree. -/
def AssignedTo (L C A₁ A₂ : Finset X) : Prop :=
  (C ⊆ A₁ ∧ Disjoint (L \ C) A₁ ∧ ¬Disjoint (L \ C) A₂) ∨
    (L \ C ⊆ A₁ ∧ Disjoint C A₁ ∧ ¬Disjoint C A₂) ∨
    (C ⊆ A₂ ∧ Disjoint (L \ C) A₂ ∧ ¬Disjoint (L \ C) A₁) ∨
    (L \ C ⊆ A₂ ∧ Disjoint C A₂ ∧ ¬Disjoint C A₁)

omit [Fintype X] in
/-- **Unfolding the assignment condition.** Let $X$ be a finite set of taxa and $L$, $C$, $A_1$,
$A_2$ subsets of $X$, such as the leaf set of a source tree, one part of a bipartition of it, and
the clusters of the two children of a node of a rooted binary phylogenetic tree. The assignment
condition for $L$, $C$, $A_1$ and $A_2$ holds exactly when one of the following holds:

1. $C \subseteq A_1$, $L \setminus C$ is disjoint from $A_1$ and meets $A_2$;
2. $L \setminus C \subseteq A_1$, $C$ is disjoint from $A_1$ and meets $A_2$;
3. $C \subseteq A_2$, $L \setminus C$ is disjoint from $A_2$ and meets $A_1$;
4. $L \setminus C \subseteq A_2$, $C$ is disjoint from $A_2$ and meets $A_1$.

Source: introduced here, for the assignment of a bipartition to a node in [P. Vachaspati and
T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact
optimization* (§2.1, Lemma 1)][vachaspati2017fastrfs], which is stated there for the bipartitions
of the source trees and the nodes of the tree. -/
theorem assignedTo_def {L C A₁ A₂ : Finset X} :
    AssignedTo L C A₁ A₂ ↔
      (C ⊆ A₁ ∧ Disjoint (L \ C) A₁ ∧ ¬Disjoint (L \ C) A₂) ∨
        (L \ C ⊆ A₁ ∧ Disjoint C A₁ ∧ ¬Disjoint C A₂) ∨
        (C ⊆ A₂ ∧ Disjoint (L \ C) A₂ ∧ ¬Disjoint (L \ C) A₁) ∨
        (L \ C ⊆ A₂ ∧ Disjoint C A₂ ∧ ¬Disjoint C A₁) :=
  Iff.rfl

-- `AssignedTo` is decidable.
omit [Fintype X] in
instance instDecidableAssignedTo (L C A₁ A₂ : Finset X) : Decidable (AssignedTo L C A₁ A₂) :=
  decidable_of_iff _ assignedTo_def.symm

omit [Fintype X] in
/-- **Tripartitions of a rooted binary tree.** Let $X$ be a finite set of taxa and $T$ a rooted
binary phylogenetic tree with leaf set $Y \subseteq X$, given by its family $H$ of clusters. Each
internal node of $T$, with child clusters $A_1$ and $A_2$, defines the tripartition
$(A_1, A_2, Y \setminus (A_1 \cup A_2))$, taken up to swapping $A_1$ and $A_2$. The set
$\mathrm{Trip}(T)$ of these tripartitions, each recorded by the unordered pair $\{A_1, A_2\}$: the
unordered pairs of disjoint clusters whose union is a cluster.

Source: introduced here, for the tripartitions in [P. Vachaspati and T. Warnow, *FastRFS: fast
and accurate Robinson-Foulds Supertrees using constrained exact optimization* (§2.1, the
definition before Lemma 1, and Theorem 1)][vachaspati2017fastrfs], which are defined there for
trees whose clusters lie in a given set of allowed clades. -/
def tripartitions (H : Finset (Finset X)) : Finset (Sym2 (Finset X)) :=
  ((H ×ˢ H).filter fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ∈ H).image fun p => s(p.1, p.2)

-- `tripartitions H` unfolded: the unordered pairs of disjoint members whose union is a member.
omit [Fintype X] in
theorem tripartitions_def (H : Finset (Finset X)) :
    tripartitions H =
      ((H ×ˢ H).filter fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ∈ H).image fun p => s(p.1, p.2) := by
  rw [tripartitions]

-- Membership in `tripartitions H`, unfolded.
omit [Fintype X] in
theorem mem_tripartitions {H : Finset (Finset X)} {s : Sym2 (Finset X)} :
    s ∈ tripartitions H ↔ ∃ A₁ ∈ H, ∃ A₂ ∈ H, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ ∈ H ∧ s(A₁, A₂) = s := by
  rw [tripartitions_def]
  constructor
  · intro hs
    obtain ⟨⟨A₁, A₂⟩, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨hp, hd, hu⟩ := mem_filter.mp hp
    obtain ⟨hA₁, hA₂⟩ := mem_product.mp hp
    exact ⟨A₁, hA₁, A₂, hA₂, hd, hu, rfl⟩
  · rintro ⟨A₁, hA₁, A₂, hA₂, hd, hu, rfl⟩
    exact mem_image.mpr ⟨(A₁, A₂), mem_filter.mpr ⟨mem_product.mpr ⟨hA₁, hA₂⟩, hd, hu⟩, rfl⟩

/-- **Support of a tripartition.** Let $X$ be a finite set of taxa, $(t_i)_{i \in I}$ a finite
family of unrooted phylogenetic trees (polytomies and repetitions allowed) whose leaf sets
$L(t_i) \subseteq X$ cover $X$, and $\{A_1, A_2\}$ an unordered pair of subsets of $X$. The
number $\mathrm{support}(A_1, A_2)$ of pairs of an index $i$ and a bipartition $[U', V']$ of $t_i$
(trivial ones included) such that, for one of the two parts $U'$ with the other part $V'$ and one
of the two orders of $A_1$ and $A_2$, $U' \subseteq A_1$, $V' \cap A_1 = \emptyset$ and
$V' \cap A_2 \neq \emptyset$. It is defined for every unordered pair, including overlapping pairs,
which are the child clusters of no node. For the clusters $A_1$, $A_2$ of the two children of a
node of a rooted binary phylogenetic tree with leaf set $Y$, it is the support of the tripartition
$(A_1, A_2, Y \setminus (A_1 \cup A_2))$ of that node.

Source: introduced here, for $\mathrm{support}(A_1, A_2)$ in [P. Vachaspati and T. Warnow,
*FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization*
(§2.1, Definition 1)][vachaspati2017fastrfs], which is defined there for a disjoint pair of
allowed clades. -/
def tripartitionSupport [Fintype ι] (P : Profile ι X) : Sym2 (Finset X) → ℕ :=
  Sym2.lift ⟨fun A₁ A₂ => ∑ i,
    ((bipartitions (P.tree i)).filter fun C => AssignedTo (P.tree i).leaves C A₁ A₂).card,
    fun A₁ A₂ => sum_congr rfl fun i _ => congrArg card (filter_congr fun C _ => by
      unfold AssignedTo
      tauto)⟩

-- `tripartitionSupport P` at an unordered pair, unfolded.
theorem tripartitionSupport_mk [Fintype ι] (P : Profile ι X) (A₁ A₂ : Finset X) :
    tripartitionSupport P s(A₁, A₂) = ∑ i,
      ((bipartitions (P.tree i)).filter fun C => AssignedTo (P.tree i).leaves C A₁ A₂).card := by
  rw [tripartitionSupport, Sym2.lift_mk]

section Decomposition

variable {Y : Finset X} {H : Finset (Finset X)}

-- One orientation of the assignment condition: `U ⊆ A₁`, `V` misses `A₁` and meets `A₂`.
omit [Fintype X] in
private def Assign (U V A₁ A₂ : Finset X) : Prop :=
  U ⊆ A₁ ∧ Disjoint V A₁ ∧ ¬Disjoint V A₂

omit [Fintype X] in
private theorem assignedTo_iff {L C A₁ A₂ : Finset X} :
    AssignedTo L C A₁ A₂ ↔ Assign C (L \ C) A₁ A₂ ∨ Assign (L \ C) C A₁ A₂ ∨
      Assign C (L \ C) A₂ A₁ ∨ Assign (L \ C) C A₂ A₁ :=
  Iff.rfl

-- Two members containing a common nonempty set are nested.
omit [Fintype X] in
private theorem nested_of_subset (hH : IsBinaryHierarchy Y H) {U E F : Finset X} (hU : U.Nonempty)
    (hE : E ∈ H) (hF : F ∈ H) (hUE : U ⊆ E) (hUF : U ⊆ F) : E ⊆ F ∨ F ⊆ E := by
  rcases hH.2.2.2.1 E hE F hF with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨x, hx⟩ := hU
    exact absurd (hUF hx) (disjoint_left.mp h (hUE hx))

-- Every member other than `Y` has a sibling: a disjoint member whose union with it is a member.
omit [Fintype X] in
private theorem exists_sibling (hH : IsBinaryHierarchy Y H) {E : Finset X} (hE : E ∈ H)
    (hEY : E ≠ Y) : ∃ F ∈ H, Disjoint E F ∧ E ∪ F ∈ H := by
  obtain ⟨hY, hsub, -, hnest, hbin⟩ := hH
  have hEY' : E ⊂ Y := ssubset_of_subset_of_ne (hsub E hE).2 hEY
  obtain ⟨P, hPmem, hmin⟩ := (H.filter (E ⊂ ·)).exists_min_image card
    ⟨Y, mem_filter.mpr ⟨hY, hEY'⟩⟩
  obtain ⟨hP, hEP⟩ := mem_filter.mp hPmem
  have hEne := (hsub E hE).1
  have hPcard : 1 < P.card := lt_of_le_of_lt hEne.card_pos (card_lt_card hEP)
  obtain ⟨P₁, hP₁, P₂, hP₂, hdisj, hunion⟩ := hbin P hP hPcard
  -- `E` lies in a child; it is that child, by minimality of `P`.
  have key : ∀ {Q R : Finset X}, Q ∈ H → R ∈ H → Disjoint Q R → Q ∪ R = P →
      ¬Disjoint E Q → E = Q := by
    intro Q R hQ hR hQR hQRP hEQ
    rcases hnest E hE Q hQ with h | h | h
    · by_contra hne
      have hlt : Q.card < P.card := by
        rw [← hQRP, card_union_of_disjoint hQR]
        have := (hsub R hR).1.card_pos
        omega
      exact absurd (hmin Q (mem_filter.mpr ⟨hQ, ssubset_of_subset_of_ne h hne⟩))
        (not_le.mpr hlt)
    · by_contra hne
      have hQE : Q ⊂ E := ssubset_of_subset_of_ne h (Ne.symm hne)
      obtain ⟨x, hxE, hxQ⟩ := exists_of_ssubset hQE
      have hxR : x ∈ R := by
        have := hEP.1 hxE
        rw [← hQRP, mem_union] at this
        exact this.resolve_left hxQ
      rcases hnest E hE R hR with h' | h' | h'
      · obtain ⟨y, hy⟩ := (hsub Q hQ).1
        exact disjoint_left.mp hQR hy (h' (h hy))
      · exact absurd (hQRP ▸ union_subset h h') (not_subset_of_ssubset hEP)
      · exact disjoint_left.mp h' hxE hxR
    · exact absurd h hEQ
  have hEmeets : ¬Disjoint E P₁ ∨ ¬Disjoint E P₂ := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨x, hx⟩ := hEne
    have := hEP.1 hx
    rw [← hunion, mem_union] at this
    rcases this with h | h
    · exact disjoint_left.mp hcon.1 hx h
    · exact disjoint_left.mp hcon.2 hx h
  rcases hEmeets with h | h
  · obtain rfl := key hP₁ hP₂ hdisj hunion h
    exact ⟨P₂, hP₂, hdisj, hunion ▸ hP⟩
  · obtain rfl := key hP₂ hP₁ hdisj.symm (by rw [union_comm, hunion]) h
    exact ⟨P₁, hP₁, hdisj.symm, by rw [union_comm, hunion]; exact hP⟩

-- Existence of a node for one orientation.
omit [Fintype X] in
private theorem exists_assign (hH : IsBinaryHierarchy Y H) {U V D : Finset X} (hD : D ∈ H)
    (hUD : U ⊆ D) (hVD : Disjoint V D) (hVY : ¬Disjoint V Y) :
    ∃ A₁ ∈ H, ∃ A₂ ∈ H, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ ∈ H ∧ Assign U V A₁ A₂ := by
  obtain ⟨E, hEmem, hmax⟩ := (H.filter fun E => U ⊆ E ∧ Disjoint V E).exists_max_image card
    ⟨D, mem_filter.mpr ⟨hD, hUD, hVD⟩⟩
  obtain ⟨hE, hUE, hVE⟩ := mem_filter.mp hEmem
  have hEY : E ≠ Y := fun h => hVY (h ▸ hVE)
  obtain ⟨F, hF, hEF, hEFH⟩ := exists_sibling hH hE hEY
  refine ⟨E, hE, F, hF, hEF, hEFH, hUE, hVE, fun hVF => ?_⟩
  have hle := hmax (E ∪ F) (mem_filter.mpr ⟨hEFH, hUE.trans subset_union_left,
    disjoint_union_right.mpr ⟨hVE, hVF⟩⟩)
  rw [card_union_of_disjoint hEF] at hle
  have := (hH.2.1 F hF).1.card_pos
  omega

-- A node for one orientation makes the bipartition supporting.
omit [Fintype X] in
private theorem rootedSupports_of_assign (hH : IsBinaryHierarchy Y H) {L C A₁ A₂ : Finset X}
    (hCL : C ⊆ L) (hA₁ : A₁ ∈ H) (hA₂ : A₂ ∈ H) :
    (Assign C (L \ C) A₁ A₂ ∨ Assign (L \ C) C A₁ A₂) → RootedSupports Y H L C := by
  have hA₂Y := (hH.2.1 A₂ hA₂).2
  rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · refine Or.inl ⟨A₁, hA₁, ?_, fun hd => h3 (hd.mono_right hA₂Y)⟩
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨hxL, hxA⟩
      by_contra hxC
      exact disjoint_left.mp h2 (mem_sdiff.mpr ⟨hxL, hxC⟩) hxA
    · intro hxC
      exact ⟨hCL hxC, h1 hxC⟩
  · refine Or.inr ⟨A₁, hA₁, ?_, fun hd => h3 (hd.mono_right hA₂Y)⟩
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨hxL, hxA⟩
      refine mem_sdiff.mpr ⟨hxL, fun hxC => disjoint_left.mp h2 hxC hxA⟩
    · intro hx
      exact ⟨(mem_sdiff.mp hx).1, h1 hx⟩

-- Same orientation at two nodes: the same node, with the children in the same order.
omit [Fintype X] in
private theorem eq_of_assign_assign (hH : IsBinaryHierarchy Y H) {U V P₁ P₂ Q₁ Q₂ : Finset X}
    (hU : U.Nonempty) (hP₁ : P₁ ∈ H) (hP₂ : P₂ ∈ H) (hQ₁ : Q₁ ∈ H) (hQ₂ : Q₂ ∈ H)
    (hP : Disjoint P₁ P₂) (hPH : P₁ ∪ P₂ ∈ H) (hQ : Disjoint Q₁ Q₂) (hQH : Q₁ ∪ Q₂ ∈ H)
    (hPa : Assign U V P₁ P₂) (hQa : Assign U V Q₁ Q₂) : P₁ = Q₁ ∧ P₂ = Q₂ := by
  have hnest := hH.2.2.2.1
  -- The first children are equal.
  have first : ∀ {P₁ P₂ Q₁ : Finset X}, P₁ ∈ H → P₂ ∈ H → Q₁ ∈ H → Disjoint P₁ P₂ →
      P₁ ∪ P₂ ∈ H → Assign U V P₁ P₂ → U ⊆ Q₁ → Disjoint V Q₁ → P₁ ⊆ Q₁ → P₁ = Q₁ := by
    intro P₁ P₂ Q₁ hP₁ hP₂ hQ₁ hP hPH hPa hUQ hVQ hPQ
    obtain ⟨hUP, -, hVP₂⟩ := hPa
    rcases nested_of_subset hH hU hPH hQ₁ (hUP.trans subset_union_left) hUQ with h | h
    · exact absurd ((disjoint_of_subset_right (subset_union_right.trans h) hVQ)) hVP₂
    · rcases hnest Q₁ hQ₁ P₂ hP₂ with h' | h' | h'
      · obtain ⟨x, hx⟩ := hU
        exact absurd (h' (hUQ hx)) (disjoint_left.mp hP (hUP hx))
      · exact absurd (disjoint_of_subset_right h' hVQ) hVP₂
      · refine Subset.antisymm hPQ fun x hx => ?_
        rcases mem_union.mp (h hx) with h'' | h''
        · exact h''
        · exact absurd h'' (disjoint_left.mp h' hx)
  have h1 : P₁ = Q₁ := by
    rcases nested_of_subset hH hU hP₁ hQ₁ hPa.1 hQa.1 with h | h
    · exact first hP₁ hP₂ hQ₁ hP hPH hPa hQa.1 hQa.2.1 h
    · exact (first hQ₁ hQ₂ hP₁ hQ hQH hQa hPa.1 hPa.2.1 h).symm
  subst h1
  -- The second children are equal.
  have second : ∀ {P₂ Q₂ : Finset X}, P₂ ∈ H → Q₂ ∈ H → Disjoint P₁ P₂ → Disjoint P₁ Q₂ →
      P₁ ∪ P₂ ∈ H → P₂.Nonempty → P₁ ∪ P₂ ⊆ P₁ ∪ Q₂ → P₂ = Q₂ := by
    intro P₂ Q₂ hP₂ hQ₂ hP hQ hPH hP₂ne hsub
    have hPQ : P₂ ⊆ Q₂ := fun x hx => by
      rcases mem_union.mp (hsub (mem_union_right _ hx)) with h | h
      · exact absurd h (disjoint_right.mp hP hx)
      · exact h
    rcases hnest (P₁ ∪ P₂) hPH Q₂ hQ₂ with h | h | h
    · obtain ⟨x, hx⟩ := hU
      exact absurd (h (mem_union_left _ (hPa.1 hx))) (disjoint_left.mp hQ (hPa.1 hx))
    · refine Subset.antisymm hPQ fun x hx => ?_
      rcases mem_union.mp (h hx) with h' | h'
      · exact absurd hx (disjoint_left.mp hQ h')
      · exact h'
    · obtain ⟨x, hx⟩ := hP₂ne
      exact absurd (hPQ hx) (disjoint_left.mp h (mem_union_right _ hx))
  have hP₂ne : P₂.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hPa.2.2 (h ▸ disjoint_empty_right V)
  have hQ₂ne : Q₂.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hQa.2.2 (h ▸ disjoint_empty_right V)
  refine ⟨rfl, ?_⟩
  rcases nested_of_subset hH hU hPH hQH (hPa.1.trans subset_union_left)
    (hQa.1.trans subset_union_left) with h | h
  · exact second hP₂ hQ₂ hP hQ hPH hP₂ne h
  · exact (second hQ₂ hP₂ hQ hP hQH hQ₂ne h).symm

-- Opposite orientations at two nodes: the same node, with the children swapped.
omit [Fintype X] in
private theorem eq_of_assign_assign_swap (hH : IsBinaryHierarchy Y H)
    {U V P₁ P₂ Q₁ Q₂ : Finset X} (hU : U.Nonempty) (hV : V.Nonempty) (hP₁ : P₁ ∈ H)
    (hP₂ : P₂ ∈ H) (hQ₁ : Q₁ ∈ H) (hQ₂ : Q₂ ∈ H) (hP : Disjoint P₁ P₂) (hPH : P₁ ∪ P₂ ∈ H)
    (hQ : Disjoint Q₁ Q₂) (hQH : Q₁ ∪ Q₂ ∈ H) (hPa : Assign U V P₁ P₂)
    (hQa : Assign V U Q₁ Q₂) : P₂ = Q₁ := by
  have hnest := hH.2.2.2.1
  obtain ⟨hUP, hVP, hVP₂⟩ := hPa
  obtain ⟨hVQ, hUQ, hUQ₂⟩ := hQa
  -- `Q₁ ⊆ P₂`.
  have hQ₁P : Q₁ ⊆ P₁ ∪ P₂ := by
    rcases hnest Q₁ hQ₁ (P₁ ∪ P₂) hPH with h | h | h
    · exact h
    · obtain ⟨x, hx⟩ := hU
      exact absurd (h (mem_union_left _ (hUP hx))) (disjoint_left.mp hUQ hx)
    · exact absurd (disjoint_of_subset_left hVQ h |>.mono_right subset_union_right) hVP₂
  have hQ₁P₂ : Q₁ ⊆ P₂ := by
    rcases hnest Q₁ hQ₁ P₁ hP₁ with h | h | h
    · obtain ⟨x, hx⟩ := hV
      exact absurd (h (hVQ hx)) (disjoint_left.mp hVP hx)
    · obtain ⟨x, hx⟩ := hU
      exact absurd (h (hUP hx)) (disjoint_left.mp hUQ hx)
    · intro x hx
      rcases mem_union.mp (hQ₁P hx) with h' | h'
      · exact absurd h' (disjoint_left.mp h hx)
      · exact h'
  -- `P₁ ⊆ Q₂`, by the same argument with the roles exchanged.
  have hP₁Q : P₁ ⊆ Q₁ ∪ Q₂ := by
    rcases hnest P₁ hP₁ (Q₁ ∪ Q₂) hQH with h | h | h
    · exact h
    · obtain ⟨x, hx⟩ := hV
      exact absurd (h (mem_union_left _ (hVQ hx))) (disjoint_left.mp hVP hx)
    · exact absurd (disjoint_of_subset_left hUP h |>.mono_right subset_union_right) hUQ₂
  have hP₁Q₂ : P₁ ⊆ Q₂ := by
    rcases hnest P₁ hP₁ Q₁ hQ₁ with h | h | h
    · obtain ⟨x, hx⟩ := hU
      exact absurd (h (hUP hx)) (disjoint_left.mp hUQ hx)
    · obtain ⟨x, hx⟩ := hV
      exact absurd (h (hVQ hx)) (disjoint_left.mp hVP hx)
    · intro x hx
      rcases mem_union.mp (hP₁Q hx) with h' | h'
      · exact absurd h' (disjoint_left.mp h hx)
      · exact h'
  -- `P₂ ⊆ Q₁`.
  refine Subset.antisymm (fun x hx => ?_) hQ₁P₂
  have hP₂Q : P₂ ⊆ Q₁ ∪ Q₂ := by
    rcases hnest P₂ hP₂ (Q₁ ∪ Q₂) hQH with h | h | h
    · exact h
    · obtain ⟨y, hy⟩ := hU
      exact absurd (h (mem_union_right _ (hP₁Q₂ (hUP hy)))) (disjoint_left.mp hP (hUP hy))
    · obtain ⟨y, hy⟩ := hV
      exact absurd (mem_union_left _ (hVQ hy)) (disjoint_left.mp h (hQ₁P₂ (hVQ hy)))
  rcases mem_union.mp (hP₂Q hx) with h | h
  · exact h
  · exfalso
    rcases hnest P₂ hP₂ Q₂ hQ₂ with h' | h' | h'
    · obtain ⟨y, hy⟩ := hV
      exact disjoint_left.mp hQ (hVQ hy) (h' (hQ₁P₂ (hVQ hy)))
    · obtain ⟨y, hy⟩ := hU
      exact disjoint_left.mp hP (hUP hy) (h' (hP₁Q₂ (hUP hy)))
    · exact disjoint_left.mp h' hx h

omit [Fintype X] in
-- In a binary hierarchy, a member is the union of at most one unordered pair of disjoint members.
private theorem sym2_eq_of_union_eq (hH : IsBinaryHierarchy Y H) {A₁ A₂ B₁ B₂ : Finset X}
    (hA₁ : A₁ ∈ H) (hA₂ : A₂ ∈ H) (hB₁ : B₁ ∈ H) (hB₂ : B₂ ∈ H) (hA : Disjoint A₁ A₂)
    (hB : Disjoint B₁ B₂) (h : A₁ ∪ A₂ = B₁ ∪ B₂) : s(A₁, A₂) = s(B₁, B₂) := by
  have hne : ∀ {E}, E ∈ H → E.Nonempty := fun hE => (hH.2.1 _ hE).1
  -- A member of one pair contained in a member of the other pair is equal to it.
  have key : ∀ {P₁ P₂ Q₁ Q₂ : Finset X}, P₁ ∈ H → P₂ ∈ H → Q₁ ∈ H → Q₂ ∈ H → Disjoint P₁ P₂ →
      Disjoint Q₁ Q₂ → P₁ ∪ P₂ = Q₁ ∪ Q₂ → P₁ ⊆ Q₁ → P₁ = Q₁ := by
    intro P₁ P₂ Q₁ Q₂ hP₁ hP₂ hQ₁ hQ₂ hP hQ hPQ hsub
    by_contra hne'
    obtain ⟨x, hxQ, hxP⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub hne')
    have hxP₂ : x ∈ P₂ := by
      have := mem_union_left Q₂ hxQ
      rw [← hPQ, mem_union] at this
      exact this.resolve_left hxP
    rcases hH.2.2.2.1 Q₁ hQ₁ P₂ hP₂ with h' | h' | h'
    · obtain ⟨y, hy⟩ := hne hP₁
      exact disjoint_left.mp hP hy (h' (hsub hy))
    · obtain ⟨y, hy⟩ := hne hQ₂
      have hyP : y ∈ P₁ ∪ P₂ := hPQ ▸ mem_union_right Q₁ hy
      rcases mem_union.mp hyP with hy' | hy'
      · exact disjoint_left.mp hQ (hsub hy') hy
      · exact disjoint_left.mp hQ (h' hy') hy
    · exact disjoint_left.mp h' hxQ hxP₂
  have rest : ∀ {P₁ P₂ Q₁ Q₂ : Finset X}, Disjoint P₁ P₂ → Disjoint Q₁ Q₂ →
      P₁ ∪ P₂ = Q₁ ∪ Q₂ → P₁ = Q₁ → P₂ = Q₂ := by
    intro P₁ P₂ Q₁ Q₂ hP hQ hPQ he
    subst he
    rw [← union_sdiff_cancel_left hP, ← union_sdiff_cancel_left hQ, hPQ]
  -- `A₁` meets `B₁` or `B₂`, and equals the member it meets.
  have meet : ∀ {Q₁ Q₂ : Finset X}, Q₁ ∈ H → Q₂ ∈ H → Disjoint Q₁ Q₂ → A₁ ∪ A₂ = Q₁ ∪ Q₂ →
      ¬Disjoint A₁ Q₁ → A₁ = Q₁ ∧ A₂ = Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂ hQ hAQ hm
    have he : A₁ = Q₁ := by
      rcases hH.2.2.2.1 A₁ hA₁ Q₁ hQ₁ with h' | h' | h'
      · exact key hA₁ hA₂ hQ₁ hQ₂ hA hQ hAQ h'
      · exact (key hQ₁ hQ₂ hA₁ hA₂ hQ hA hAQ.symm h').symm
      · exact absurd h' hm
    exact ⟨he, rest hA hQ hAQ he⟩
  obtain ⟨x, hx⟩ := hne hA₁
  have hxB : x ∈ B₁ ∪ B₂ := h ▸ mem_union_left A₂ hx
  rcases mem_union.mp hxB with hx' | hx'
  · obtain ⟨rfl, rfl⟩ := meet hB₁ hB₂ hB h (not_disjoint_iff.mpr ⟨x, hx, hx'⟩)
    rfl
  · obtain ⟨rfl, rfl⟩ := meet hB₂ hB₁ hB.symm (by rw [h, union_comm])
      (not_disjoint_iff.mpr ⟨x, hx, hx'⟩)
    exact Sym2.eq_swap

omit [Fintype X] in
/-- **One tripartition for each internal node.** Let $X$ be a finite set of taxa and $T$ a rooted
binary phylogenetic tree with leaf set $Y \subseteq X$, given by its family $H$ of clusters, a
binary hierarchy on $Y$: nonempty subsets of $Y$, among them $Y$ and every singleton, any two nested
or disjoint, every member with at least two elements the disjoint union of two members. Then the
unordered pairs $\{A_1, A_2\}$ of disjoint clusters whose union is a cluster are as many as the
clusters with at least two elements, the internal nodes of $T$.

Source: derived here. -/
theorem card_tripartitions (hH : IsBinaryHierarchy Y H) :
    (tripartitions H).card = (H.filter fun P => 1 < P.card).card := by
  have hne : ∀ {E}, E ∈ H → E.Nonempty := fun hE => (hH.2.1 _ hE).1
  let u : Sym2 (Finset X) → Finset X :=
    Sym2.lift ⟨fun A₁ A₂ => A₁ ∪ A₂, fun A₁ A₂ => union_comm A₁ A₂⟩
  refine card_bij (fun s _ => u s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨A₁, hA₁, A₂, hA₂, hd, hu, rfl⟩ := mem_tripartitions.mp hs
    refine mem_filter.mpr ⟨hu, ?_⟩
    change 1 < (A₁ ∪ A₂).card
    rw [card_union_of_disjoint hd]
    have := (hne hA₁).card_pos
    have := (hne hA₂).card_pos
    omega
  · intro s hs s' hs' he
    obtain ⟨A₁, hA₁, A₂, hA₂, hd, -, rfl⟩ := mem_tripartitions.mp hs
    obtain ⟨B₁, hB₁, B₂, hB₂, hd', -, rfl⟩ := mem_tripartitions.mp hs'
    exact sym2_eq_of_union_eq hH hA₁ hA₂ hB₁ hB₂ hd hd' he
  · intro P hP
    obtain ⟨hPH, hcard⟩ := mem_filter.mp hP
    obtain ⟨D₁, hD₁, D₂, hD₂, hd, hu⟩ := hH.2.2.2.2 P hPH hcard
    exact ⟨s(D₁, D₂), mem_tripartitions.mpr ⟨D₁, hD₁, D₂, hD₂, hd, hu ▸ hPH, rfl⟩, hu⟩

/-- **A supporting bipartition is assigned to exactly one node** (Lemma 1 of Vachaspati and
Warnow). Let $X$ be a finite set of taxa, $Y \subseteq X$, and $T$ a rooted binary phylogenetic
tree with leaf set $Y$, given by its family $H$ of clusters, a binary hierarchy on $Y$: nonempty
subsets of $Y$, among them $Y$ and every singleton, any two nested or disjoint, every member with
at least two elements the disjoint union of two members. Its internal nodes are the members
$A_1 \cup A_2$ with child clusters $A_1$, $A_2$, disjoint members of $H$. Let $t$ be an unrooted
phylogenetic tree with leaf set $L \subseteq X$ and $[C, L \setminus C]$ a bipartition of $t$.
Say the bipartition is assigned to the node with children $A_1$, $A_2$ when, for one of its parts
$U'$ with the other part $V'$ and one order of the children, $U' \subseteq A_1$,
$V' \cap A_1 = \emptyset$ and $V' \cap A_2 \neq \emptyset$. Then:

1. the bipartition is assigned to some internal node of $T$ if and only if one of its parts is the
   trace on $L$ of a cluster of $T$ and the other part has a leaf in $Y$;
2. it is assigned to at most one internal node: any two pairs of children to which it is assigned
   are equal as unordered pairs.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2.1, Lemma 1)][vachaspati2017fastrfs], stated there for
rooted binary trees whose clusters lie in a given set of allowed clades, and where the support is
defined for source trees whose leaves all lie in $Y$, for which the second condition of item 1
always holds; for other trees the statement is derived here. -/
theorem rootedSupports_iff_exists_assignedTo (hH : IsBinaryHierarchy Y H) {t : InputTree X}
    {C : Finset X} (hC : C ∈ bipartitions t) :
    (RootedSupports Y H t.leaves C ↔ ∃ A₁ ∈ H, ∃ A₂ ∈ H, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ ∈ H ∧
        AssignedTo t.leaves C A₁ A₂) ∧
      ∀ A₁ ∈ H, ∀ A₂ ∈ H, ∀ B₁ ∈ H, ∀ B₂ ∈ H, Disjoint A₁ A₂ → A₁ ∪ A₂ ∈ H →
        Disjoint B₁ B₂ → B₁ ∪ B₂ ∈ H → AssignedTo t.leaves C A₁ A₂ →
        AssignedTo t.leaves C B₁ B₂ → s(A₁, A₂) = s(B₁, B₂) := by
  have hCL := subset_of_mem_bipartitions hC
  have hC0 := nonempty_of_mem_bipartitions hC
  have hLC := sdiff_nonempty_of_mem_bipartitions hC
  set L := t.leaves
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (⟨D, hD, hDC, hY⟩ | ⟨D, hD, hDC, hY⟩)
    · obtain ⟨A₁, hA₁, A₂, hA₂, hd, hu, ha⟩ := exists_assign hH hD (hDC ▸ inter_subset_right)
        (disjoint_left.mpr fun x hx hxD =>
          (mem_sdiff.mp hx).2 (hDC ▸ mem_inter.mpr ⟨(mem_sdiff.mp hx).1, hxD⟩)) hY
      exact ⟨A₁, hA₁, A₂, hA₂, hd, hu, Or.inl ha⟩
    · obtain ⟨A₁, hA₁, A₂, hA₂, hd, hu, ha⟩ := exists_assign hH hD (hDC ▸ inter_subset_right)
        (disjoint_left.mpr fun x hx hxD =>
          (mem_sdiff.mp (hDC ▸ mem_inter.mpr ⟨hCL hx, hxD⟩)).2 hx) hY
      exact ⟨A₁, hA₁, A₂, hA₂, hd, hu, Or.inr (Or.inl ha)⟩
  · rintro ⟨A₁, hA₁, A₂, hA₂, -, -, ha⟩
    rcases assignedTo_iff.mp ha with h | h | h | h
    · exact rootedSupports_of_assign hH hCL hA₁ hA₂ (Or.inl h)
    · exact rootedSupports_of_assign hH hCL hA₁ hA₂ (Or.inr h)
    · exact rootedSupports_of_assign hH hCL hA₂ hA₁ (Or.inl h)
    · exact rootedSupports_of_assign hH hCL hA₂ hA₁ (Or.inr h)
  · intro A₁ hA₁ A₂ hA₂ B₁ hB₁ B₂ hB₂ hA hAH hB hBH ha hb
    have hA' : Disjoint A₂ A₁ := hA.symm
    have hB' : Disjoint B₂ B₁ := hB.symm
    have hAH' : A₂ ∪ A₁ ∈ H := union_comm A₁ A₂ ▸ hAH
    have hBH' : B₂ ∪ B₁ ∈ H := union_comm B₁ B₂ ▸ hBH
    have same : ∀ {U V P₁ P₂ Q₁ Q₂ : Finset X}, U.Nonempty → P₁ ∈ H → P₂ ∈ H → Q₁ ∈ H → Q₂ ∈ H →
        Disjoint P₁ P₂ → P₁ ∪ P₂ ∈ H → Disjoint Q₁ Q₂ → Q₁ ∪ Q₂ ∈ H → Assign U V P₁ P₂ →
        Assign U V Q₁ Q₂ → s(P₁, P₂) = s(Q₁, Q₂) := by
      intro U V P₁ P₂ Q₁ Q₂ hU hP₁ hP₂ hQ₁ hQ₂ hP hPH hQ hQH hPa hQa
      obtain ⟨rfl, rfl⟩ := eq_of_assign_assign hH hU hP₁ hP₂ hQ₁ hQ₂ hP hPH hQ hQH hPa hQa
      rfl
    have swap : ∀ {U V P₁ P₂ Q₁ Q₂ : Finset X}, U.Nonempty → V.Nonempty → P₁ ∈ H → P₂ ∈ H →
        Q₁ ∈ H → Q₂ ∈ H → Disjoint P₁ P₂ → P₁ ∪ P₂ ∈ H → Disjoint Q₁ Q₂ → Q₁ ∪ Q₂ ∈ H →
        Assign U V P₁ P₂ → Assign V U Q₁ Q₂ → s(P₁, P₂) = s(Q₂, Q₁) := by
      intro U V P₁ P₂ Q₁ Q₂ hU hV hP₁ hP₂ hQ₁ hQ₂ hP hPH hQ hQH hPa hQa
      have e2 := eq_of_assign_assign_swap hH hU hV hP₁ hP₂ hQ₁ hQ₂ hP hPH hQ hQH hPa hQa
      have e1 := eq_of_assign_assign_swap hH hV hU hQ₁ hQ₂ hP₁ hP₂ hQ hQH hP hPH hQa hPa
      rw [e1, e2]
    rcases assignedTo_iff.mp ha with h | h | h | h <;>
      rcases assignedTo_iff.mp hb with h' | h' | h' | h'
    · exact same hC0 hA₁ hA₂ hB₁ hB₂ hA hAH hB hBH h h'
    · exact swap hC0 hLC hA₁ hA₂ hB₁ hB₂ hA hAH hB hBH h h' |>.trans (Sym2.eq_swap)
    · exact (same hC0 hA₁ hA₂ hB₂ hB₁ hA hAH hB' hBH' h h').trans Sym2.eq_swap
    · exact swap hC0 hLC hA₁ hA₂ hB₂ hB₁ hA hAH hB' hBH' h h'
    · exact swap hLC hC0 hA₁ hA₂ hB₁ hB₂ hA hAH hB hBH h h' |>.trans (Sym2.eq_swap)
    · exact same hLC hA₁ hA₂ hB₁ hB₂ hA hAH hB hBH h h'
    · exact swap hLC hC0 hA₁ hA₂ hB₂ hB₁ hA hAH hB' hBH' h h'
    · exact (same hLC hA₁ hA₂ hB₂ hB₁ hA hAH hB' hBH' h h').trans Sym2.eq_swap
    · exact Sym2.eq_swap.trans (same hC0 hA₂ hA₁ hB₁ hB₂ hA' hAH' hB hBH h h')
    · exact Sym2.eq_swap.trans (swap hC0 hLC hA₂ hA₁ hB₁ hB₂ hA' hAH' hB hBH h h' |>.trans
        Sym2.eq_swap)
    · exact Sym2.eq_swap.trans ((same hC0 hA₂ hA₁ hB₂ hB₁ hA' hAH' hB' hBH' h h').trans
        Sym2.eq_swap)
    · exact Sym2.eq_swap.trans (swap hC0 hLC hA₂ hA₁ hB₂ hB₁ hA' hAH' hB' hBH' h h')
    · exact Sym2.eq_swap.trans (swap hLC hC0 hA₂ hA₁ hB₁ hB₂ hA' hAH' hB hBH h h' |>.trans
        Sym2.eq_swap)
    · exact Sym2.eq_swap.trans (same hLC hA₂ hA₁ hB₁ hB₂ hA' hAH' hB hBH h h')
    · exact Sym2.eq_swap.trans (swap hLC hC0 hA₂ hA₁ hB₂ hB₁ hA' hAH' hB' hBH' h h')
    · exact Sym2.eq_swap.trans ((same hLC hA₂ hA₁ hB₂ hB₁ hA' hAH' hB' hBH' h h').trans
        Sym2.eq_swap)

/-- **The support of a rooted binary tree is a sum over its tripartitions** (Theorem 1 of
Vachaspati and Warnow). Let $X$ be a finite set of taxa, $(t_i)_{i \in I}$ a finite family of
unrooted phylogenetic trees (polytomies and repetitions allowed) whose leaf sets
$L(t_i) \subseteq X$ cover $X$, $Y \subseteq X$, and $T$ a rooted binary phylogenetic tree with
leaf set $Y$, given by its family $H$ of clusters, a binary hierarchy on $Y$. Let the support of
the family for $T$ be the number of pairs of an index $i$ and a bipartition $[A', B']$ of $t_i$
(trivial ones included) such that $A'$ or $B'$ is the trace on $L(t_i)$ of a cluster of $T$ and
the other part has a leaf in $Y$. For each internal node with child clusters $A_1$, $A_2$, let
$\mathrm{support}(A_1, A_2)$ be the number of pairs of an index $i$ and a bipartition $[U', V']$ of
$t_i$ such that, for one of its parts $U'$ with the other part $V'$ and one order of $A_1$, $A_2$,
$U' \subseteq A_1$, $V' \cap A_1 = \emptyset$ and $V' \cap A_2 \neq \emptyset$. Then the support of
the family for $T$ is $\sum \mathrm{support}(A_1, A_2)$, over the tripartitions
$(A_1, A_2, Y \setminus (A_1 \cup A_2))$ of the internal nodes of $T$.

Source: [P. Vachaspati and T. Warnow, *FastRFS: fast and accurate Robinson-Foulds Supertrees
using constrained exact optimization* (§2.1, Theorem 1)][vachaspati2017fastrfs], stated there for
rooted binary trees whose clusters lie in a given set of allowed clades, and where the support is
defined for source trees whose leaves all lie in $Y$, for which the condition that the other part
has a leaf in $Y$ always holds; for other trees the statement is derived here. -/
theorem rootedSupport_eq_sum_tripartitionSupport [Fintype ι] (P : Profile ι X)
    (hH : IsBinaryHierarchy Y H) :
    rootedSupport P Y H = ∑ s ∈ tripartitions H, tripartitionSupport P s := by
  classical
  -- The indicator of a bipartition being assigned to the node of an unordered pair of children.
  let g : ι → Finset X → Sym2 (Finset X) → ℕ := fun i C => Sym2.lift
    ⟨fun A₁ A₂ => if AssignedTo (P.tree i).leaves C A₁ A₂ then 1 else 0, fun A₁ A₂ =>
      if_congr (by unfold AssignedTo; tauto) rfl rfl⟩
  have hg : ∀ i C A₁ A₂, g i C s(A₁, A₂) =
      if AssignedTo (P.tree i).leaves C A₁ A₂ then 1 else 0 := fun _ _ _ _ => rfl
  have h1 : ∀ s, tripartitionSupport P s = ∑ i, ∑ C ∈ bipartitions (P.tree i), g i C s := by
    intro s
    induction s using Sym2.ind with
    | h A₁ A₂ =>
      simp only [tripartitionSupport, Sym2.lift_mk, hg, card_filter]
  have h2 : ∀ i, ∀ C ∈ bipartitions (P.tree i), ∑ s ∈ tripartitions H, g i C s =
      if RootedSupports Y H (P.tree i).leaves C then 1 else 0 := by
    intro i C hC
    have hlem := rootedSupports_iff_exists_assignedTo hH hC
    split_ifs with hs
    · obtain ⟨A₁, hA₁, A₂, hA₂, hd, hu, ha⟩ := hlem.1.mp hs
      have hs₀ : s(A₁, A₂) ∈ tripartitions H :=
        mem_tripartitions.mpr ⟨A₁, hA₁, A₂, hA₂, hd, hu, rfl⟩
      rw [sum_eq_single_of_mem _ hs₀]
      · simp only [hg, ha, ite_true]
      · intro s hs' hne
        obtain ⟨B₁, hB₁, B₂, hB₂, hd', hu', rfl⟩ := mem_tripartitions.mp hs'
        have hb : ¬AssignedTo (P.tree i).leaves C B₁ B₂ := fun hb =>
          hne (hlem.2 B₁ hB₁ B₂ hB₂ A₁ hA₁ A₂ hA₂ hd' hu' hd hu hb ha)
        simp only [hg, hb, ite_false]
    · refine sum_eq_zero fun s hs' => ?_
      obtain ⟨B₁, hB₁, B₂, hB₂, hd', hu', rfl⟩ := mem_tripartitions.mp hs'
      have hb : ¬AssignedTo (P.tree i).leaves C B₁ B₂ := fun hb =>
        hs (hlem.1.mpr ⟨B₁, hB₁, B₂, hB₂, hd', hu', hb⟩)
      simp only [hg, hb, ite_false]
  rw [sum_congr rfl fun s _ => h1 s, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, card_filter]
  exact sum_congr rfl fun C hC => (h2 i C hC).symm

end Decomposition

end Domains.Biology.Phylogenetics.RobinsonFouldsSupertreeSupport
