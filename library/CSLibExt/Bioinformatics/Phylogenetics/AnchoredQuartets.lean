/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Mathlib.Data.Finset.Max

/-!
# Testing an edge split with two fixed anchors

For an unrooted binary tree and a proposed split, fix one taxon on each side. The split is
an edge split exactly when the tree displays every quartet pairing each anchor with one
other taxon from its own side. We count the distinct four-taxon sets queried by this test.
-/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace Cslib.Bioinformatics.Phylogenetics.Splits

section Queries

variable {X : Type*} [DecidableEq X] {A B : Finset X} {a b : X}

/-- The free pairs `(x, y)` for queries `ax | by`, with `x` in `A` other than `a` and `y`
in `B` other than `b`. The anchors `a` and `b` stay fixed throughout the test. -/
def anchoredQuartetQueries (A B : Finset X) (a b : X) : Finset (X × X) :=
  A.erase a ×ˢ B.erase b

/-- For disjoint finite sets `A` and `B` with anchors `a ∈ A` and `b ∈ B`, each query
`ax | by` with `x ∈ A` other than `a` and `y ∈ B` other than `b` uses four distinct taxa. -/
theorem nodup_of_mem_anchoredQuartetQueries (hd : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B)
    {p : X × X} (hp : p ∈ anchoredQuartetQueries A B a b) : [a, p.1, b, p.2].Nodup := by
  simp only [anchoredQuartetQueries, Finset.mem_product, Finset.mem_erase] at hp
  obtain ⟨⟨hxa, hx⟩, ⟨hyb, hy⟩⟩ := hp
  have cross := Finset.disjoint_iff_ne.mp hd
  simp [hxa.symm, hyb.symm, cross _ ha _ hb, cross _ ha _ hy, cross _ hx _ hb, cross _ hx _ hy]

/-- For finite sets `A` and `B` with anchors `a ∈ A` and `b ∈ B`, the number of pairs `(x, y)`
with `x ∈ A` other than `a` and `y ∈ B` other than `b` is `(|A| - 1)(|B| - 1)`. It is zero
if either set is a singleton. -/
theorem card_anchoredQuartetQueries (ha : a ∈ A) (hb : b ∈ B) :
    (anchoredQuartetQueries A B a b).card = (A.card - 1) * (B.card - 1) := by
  rw [anchoredQuartetQueries, Finset.card_product, Finset.card_erase_of_mem ha,
    Finset.card_erase_of_mem hb]

/-- For disjoint finite sets `A` and `B` with anchors `a ∈ A` and `b ∈ B`, the number of
four-taxon sets `{a, x, b, y}` with `x ∈ A` other than `a` and `y ∈ B` other than `b` is
`(|A| - 1)(|B| - 1)`. A singleton side gives no such sets. -/
theorem card_image_anchoredQuartetQueries (hd : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) :
    ((anchoredQuartetQueries A B a b).image fun p => ({a, p.1, b, p.2} : Finset X)).card =
      (A.card - 1) * (B.card - 1) := by
  rw [Finset.card_image_of_injOn, card_anchoredQuartetQueries ha hb]
  rintro ⟨x, y⟩ hp ⟨u, v⟩ hq he
  simp only [Finset.mem_coe, anchoredQuartetQueries, Finset.mem_product, Finset.mem_erase] at hp hq
  change ({a, x, b, y} : Finset X) = {a, u, b, v} at he
  have hx : x ∈ ({a, u, b, v} : Finset X) := by rw [← he]; simp
  have hy : y ∈ ({a, u, b, v} : Finset X) := by rw [← he]; simp
  have cross := Finset.disjoint_iff_ne.mp hd
  apply Prod.ext
  · simpa [hp.1.1, cross _ hp.1.2 _ hb, cross _ hp.1.2 _ hq.2.2] using hx
  · simpa [hp.2.1, (cross _ ha _ hp.2.2).symm, (cross _ hq.1.2 _ hp.2.2).symm] using hy

end Queries

variable {X : Type} [Fintype X] [DecidableEq X]

/-- In an unrooted binary tree on a finite set of taxa, fix any `a` in a proposed side `A`
and any `b` outside it. An edge separates `A` from its complement exactly when every query
`ax | by` with `x ∈ A` other than `a` and `y ∉ A` other than `b` is displayed by the tree.
A singleton side gives an empty test and a pendant edge split. -/
theorem mem_edgeSplits_iff_anchoredQuartetQueries (T : UnrootedBinaryTree X) {A : Finset X}
    {a b : X} (ha : a ∈ A) (hb : b ∉ A) :
    A ∈ edgeSplits T ↔ ∀ p ∈ anchoredQuartetQueries A Aᶜ a b, DisplaysQuartet T a p.1 b p.2 := by
  constructor
  · intro hA p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact ⟨A, hA, ha, (Finset.mem_erase.mp hx).2, hb,
      Finset.mem_compl.mp (Finset.mem_erase.mp hy).2⟩
  intro h
  -- Among the edge sides containing A but not b, take a smallest one C.
  let upper := (edgeSplits T).filter fun C => A ⊆ C ∧ b ∉ C
  have hH := isBinaryHierarchy_clusterSet T b
  have hne : upper.Nonempty := by
    refine ⟨Finset.univ.erase b, Finset.mem_filter.mpr ⟨mem_edgeSplits_of_mem_clusterSet hH.1,
      ?_, Finset.notMem_erase _ _⟩⟩
    exact fun x hx => Finset.mem_erase.mpr ⟨fun e => hb (e ▸ hx), Finset.mem_univ _⟩
  obtain ⟨C, hC, hmin⟩ := upper.exists_min_image Finset.card hne
  obtain ⟨hCT, hAC, hbC⟩ := Finset.mem_filter.mp hC
  suffices C ⊆ A by rwa [Finset.Subset.antisymm hAC this]
  intro y hy
  by_contra hyA
  -- A largest side D containing a but avoiding b and y contains every witness to ax | by.
  let lower := (edgeSplits T).filter fun D => a ∈ D ∧ b ∉ D ∧ y ∉ D
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hay : a ≠ y := fun e => hyA (e ▸ ha)
  have hlow : lower.Nonempty := by
    refine ⟨{a}, Finset.mem_filter.mpr ⟨mem_edgeSplits_of_mem_clusterSet
      (hH.2.2.1 a (by simp [hab])), by simp [hab.symm, hay.symm]⟩⟩
  obtain ⟨D, hD, hmax⟩ := lower.exists_max_image Finset.card hlow
  obtain ⟨hDT, haD, hbD, hyD⟩ := Finset.mem_filter.mp hD
  have hAD : A ⊆ D := by
    intro x hx
    by_cases hxa : x = a
    · exact hxa.symm ▸ haD
    have hp : (x, y) ∈ anchoredQuartetQueries A Aᶜ a b :=
      Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩,
        Finset.mem_erase.mpr ⟨fun e => hbC (e ▸ hy), Finset.mem_compl.mpr hyA⟩⟩
    obtain ⟨E, hET, haE, hxE, hbE, hyE⟩ := h _ hp
    rcases (compatible_iff_nested_or_disjoint hbE hbD).mp
        (compatible_of_mem_edgeSplits hET hDT) with hED | hDE | hd
    · exact hED hxE
    · have hEq := Finset.eq_of_subset_of_card_le hDE
        (hmax E (Finset.mem_filter.mpr ⟨hET, haE, hbE, hyE⟩))
      exact hEq.symm ▸ hxE
    · exact (Finset.disjoint_left.mp hd haE haD).elim
  -- D would be a strictly smaller candidate than C.
  rcases (compatible_iff_nested_or_disjoint hbC hbD).mp
      (compatible_of_mem_edgeSplits hCT hDT) with hCD | hDC | hd
  · exact hyD (hCD hy)
  · have hEq := Finset.eq_of_subset_of_card_le hDC
      (hmin D (Finset.mem_filter.mpr ⟨hDT, hAD, hbD⟩))
    exact hyD (hEq.symm ▸ hy)
  · exact Finset.disjoint_left.mp hd (hAC ha) haD

end Cslib.Bioinformatics.Phylogenetics.Splits
