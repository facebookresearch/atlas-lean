/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.YoungTableaux.HookLength
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Nth

/-!
# Young diagrams of beta-sets

A *beta-set* is a finite set `B` of natural numbers. Its members are called *beads* and the other
natural numbers *gaps*. The beads in decreasing order number the rows of a Young diagram and the
gaps in increasing order number its columns: the cell in the row of the bead `x` and the column of
the gap `y` is present exactly when `y < x`.

* `YoungDiagram.ofBetaSet`: the Young diagram of a beta-set;
* `YoungDiagram.hookLength_ofBetaSet`: the hook length of the cell of `x` and `y` is `x - y`;
* `YoungDiagram.map_hookLength_ofBetaSet`: the hook lengths, with multiplicity, are the differences
  `x - y` over the beads `x` and the gaps `y < x`;
* `YoungDiagram.card_ofBetaSet_add_choose`: the number of cells in terms of the sum of the beads;
* `YoungDiagram.colLen_zero_ofBetaSet`: if `0` is a gap, the diagram has one row for each bead.
-/

public section

open Finset
open MathlibExt.Combinatorics.YoungTableaux.HookLength

namespace YoungDiagram

/-- **Number of beads above a number.** For a finite set `B` of natural numbers and a natural
number `x`, the number of members of `B` that are greater than `x`. -/
@[expose] def beadsAbove (B : Finset ℕ) (x : ℕ) : ℕ := #{z ∈ B | x < z}

/-- **Number of gaps below a number.** For a finite set `B` of natural numbers and a natural
number `y`, the number of natural numbers less than `y` that are not in `B`. -/
@[expose] def gapsBelow (B : Finset ℕ) (y : ℕ) : ℕ := #{z ∈ range y | z ∉ B}

/-- **Bead–gap pairs.** For a finite set `B` of natural numbers, the finite set of all pairs
`(x, y)` of natural numbers with `x ∈ B`, `y ∉ B` and `y < x`. -/
@[expose] def beadGapPairs (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  {c ∈ B ×ˢ range (B.sup id) | c.2 < c.1 ∧ c.2 ∉ B}

theorem mem_beadGapPairs {B : Finset ℕ} {x y : ℕ} :
    (x, y) ∈ beadGapPairs B ↔ x ∈ B ∧ y < x ∧ y ∉ B := by
  simp only [beadGapPairs, mem_filter, mem_product, mem_range]
  exact ⟨fun ⟨⟨hx, _⟩, h, hy⟩ ↦ ⟨hx, h, hy⟩,
    fun ⟨hx, h, hy⟩ ↦ ⟨⟨hx, h.trans_le (Finset.le_sup (f := id) hx)⟩, h, hy⟩⟩

private theorem beadsAbove_lt {B : Finset ℕ} {x x' : ℕ} (hx' : x' ∈ B) (h : x < x') :
    beadsAbove B x' < beadsAbove B x := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).mpr ⟨x', by simp [hx', h], by simp⟩)
  simp only [mem_filter] at hz ⊢
  exact ⟨hz.1, h.trans hz.2⟩

private theorem gapsBelow_lt {B : Finset ℕ} {y y' : ℕ} (hy : y ∉ B) (h : y < y') :
    gapsBelow B y < gapsBelow B y' := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).mpr ⟨y, by simp [hy, h], by simp⟩)
  simp only [mem_filter, mem_range] at hz ⊢
  exact ⟨hz.1.trans h, hz.2⟩

private theorem beadsAbove_injOn (B : Finset ℕ) : Set.InjOn (beadsAbove B) B := by
  intro x hx x' hx' h
  rcases lt_trichotomy x x' with hlt | rfl | hlt
  · exact absurd h (beadsAbove_lt hx' hlt).ne'
  · rfl
  · exact absurd h (beadsAbove_lt hx hlt).ne

private theorem gapsBelow_injOn (B : Finset ℕ) : Set.InjOn (gapsBelow B) (B : Set ℕ)ᶜ := by
  intro y hy y' hy' h
  rcases lt_trichotomy y y' with hlt | rfl | hlt
  · exact absurd h (gapsBelow_lt hy hlt).ne
  · rfl
  · exact absurd h (gapsBelow_lt hy' hlt).ne'

private theorem beadsAbove_lt_card {B : Finset ℕ} {x : ℕ} (hx : x ∈ B) : beadsAbove B x < #B :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, hx, by simp⟩)

private theorem exists_beadsAbove_eq {B : Finset ℕ} {i : ℕ} (hi : i < #B) :
    ∃ x ∈ B, beadsAbove B x = i := by
  have himg : B.image (beadsAbove B) = range #B := by
    refine eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (beadsAbove_lt_card hx)
    · rw [card_range, card_image_of_injOn (beadsAbove_injOn B)]
  exact mem_image.mp (himg ▸ mem_range.mpr hi)

private theorem exists_gapsBelow_eq (B : Finset ℕ) (j : ℕ) : ∃ y ∉ B, gapsBelow B y = j := by
  have hinf : (Set.ofPred (· ∉ B)).Infinite := B.finite_toSet.infinite_compl
  refine ⟨Nat.nth (· ∉ B) j, Nat.nth_mem_of_infinite hinf j, ?_⟩
  rw [gapsBelow, ← Nat.count_eq_card_filter_range]
  exact Nat.count_nth_of_infinite hinf j

/-- **Young diagram of a beta-set.** Let `B` be a finite set of natural numbers, whose members are
called beads; the other natural numbers are called gaps. The Young diagram of `B` has, for every
bead `x` and every gap `y < x`, the cell whose row is the number of beads greater than `x` and
whose column is the number of gaps less than `y` (rows and columns are numbered from `0`), and no
other cells. -/
@[expose] def ofBetaSet (B : Finset ℕ) : YoungDiagram where
  cells := (beadGapPairs B).image fun c ↦ (beadsAbove B c.1, gapsBelow B c.2)
  isLowerSet := by
    rintro _ ⟨i', j'⟩ hle hmem
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp (mem_coe.mp hmem)
    obtain ⟨hx, hlt, hy⟩ := mem_beadGapPairs.mp hxy
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
    obtain ⟨x', hx', rfl⟩ := exists_beadsAbove_eq (hi.trans_lt (beadsAbove_lt_card hx))
    obtain ⟨y', hy', rfl⟩ := exists_gapsBelow_eq B j'
    have h₁ : x ≤ x' := le_of_not_gt fun h ↦ (beadsAbove_lt hx h).not_ge hi
    have h₂ : y' ≤ y := le_of_not_gt fun h ↦ (gapsBelow_lt hy h).not_ge hj
    exact mem_coe.mpr (mem_image.mpr
      ⟨(x', y'), mem_beadGapPairs.mpr ⟨hx', h₂.trans_lt (hlt.trans_le h₁), hy'⟩, rfl⟩)

/-- **Cells of the Young diagram of a beta-set.** Let `B` be a finite set of natural numbers,
`x ∈ B` and `y ∉ B`. The cell whose row is the number of members of `B` greater than `x` and whose
column is the number of natural numbers less than `y` outside `B` is in the Young diagram of `B`
if and only if `y < x`. -/
theorem mem_ofBetaSet {B : Finset ℕ} {x y : ℕ} (hx : x ∈ B) (hy : y ∉ B) :
    (beadsAbove B x, gapsBelow B y) ∈ ofBetaSet B ↔ y < x := by
  change _ ∈ (beadGapPairs B).image _ ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨⟨x', y'⟩, hxy, h⟩
    obtain ⟨hx', hlt, hy'⟩ := mem_beadGapPairs.mp hxy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rwa [← beadsAbove_injOn B hx' hx h₁, ← gapsBelow_injOn B hy' hy h₂]
  · exact fun h ↦ ⟨(x, y), mem_beadGapPairs.mpr ⟨hx, h, hy⟩, rfl⟩

private theorem rowLen_ofBetaSet {B : Finset ℕ} {x : ℕ} (hx : x ∈ B) :
    (ofBetaSet B).rowLen (beadsAbove B x) = gapsBelow B x := by
  apply eq_of_forall_lt_iff
  intro j
  obtain ⟨y, hy, rfl⟩ := exists_gapsBelow_eq B j
  rw [← mem_iff_lt_rowLen, mem_ofBetaSet hx hy]
  refine ⟨gapsBelow_lt hy, fun h ↦ ?_⟩
  by_contra hlt
  exact h.not_ge (card_le_card
    (filter_subset_filter _ (range_subset_range.mpr (not_lt.mp hlt))))

private theorem colLen_ofBetaSet {B : Finset ℕ} {y : ℕ} (hy : y ∉ B) :
    (ofBetaSet B).colLen (gapsBelow B y) = beadsAbove B y := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen]
  by_cases hi : i < #B
  · obtain ⟨x, hx, rfl⟩ := exists_beadsAbove_eq hi
    rw [mem_ofBetaSet hx hy]
    refine ⟨beadsAbove_lt hx, fun h ↦ ?_⟩
    by_contra hlt
    refine h.not_ge (card_le_card fun z hz ↦ ?_)
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, (not_lt.mp hlt).trans_lt hz.2⟩
  · refine iff_of_false (fun h ↦ hi ?_) fun h ↦ hi (h.trans_le (card_le_card (filter_subset _ _)))
    obtain ⟨⟨x', y'⟩, hxy, h⟩ := mem_image.mp (show _ ∈ (beadGapPairs B).image _ from h)
    rw [← (Prod.mk.inj h).1]
    exact beadsAbove_lt_card (mem_beadGapPairs.mp hxy).1

private theorem gapsBelow_add (B : Finset ℕ) (x : ℕ) : gapsBelow B x + #{z ∈ B | z < x} = x := by
  have h := card_filter_add_card_filter_not (s := range x) (fun z ↦ z ∉ B)
  have h' : {z ∈ range x | ¬ z ∉ B} = {z ∈ B | z < x} := by
    ext z
    simp [and_comm]
  rwa [card_range, h'] at h

private theorem beadsAbove_add {B : Finset ℕ} {y : ℕ} (hy : y ∉ B) :
    beadsAbove B y + #{z ∈ B | z < y} = #B := by
  have h := card_filter_add_card_filter_not (s := B) (fun z ↦ y < z)
  have h' : {z ∈ B | ¬ y < z} = {z ∈ B | z < y} := by
    refine filter_congr fun z hz ↦ ?_
    have : z ≠ y := fun h ↦ hy (h ▸ hz)
    omega
  rwa [h'] at h

private theorem beadsAbove_add_one {B : Finset ℕ} {x : ℕ} (hx : x ∈ B) :
    beadsAbove B x + #{z ∈ B | z < x} + 1 = #B := by
  have h := card_filter_add_card_filter_not (s := B) (fun z ↦ x < z)
  have h' : {z ∈ B | ¬ x < z} = insert x {z ∈ B | z < x} := by
    ext z
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hz, h⟩
      exact (not_lt.mp h).eq_or_lt.imp_right fun h ↦ ⟨hz, h⟩
    · rintro (rfl | ⟨hz, h⟩)
      · exact ⟨hx, lt_irrefl _⟩
      · exact ⟨hz, h.not_gt⟩
  rwa [h', card_insert_of_notMem (by simp), ← add_assoc] at h

/-- **Hook lengths of the Young diagram of a beta-set.** Let `B` be a finite set of natural
numbers, `x ∈ B` and `y ∉ B` with `y < x`. In the Young diagram of `B`, the cell whose row is the
number of members of `B` greater than `x` and whose column is the number of natural numbers less
than `y` outside `B` has hook length `x - y`. -/
theorem hookLength_ofBetaSet {B : Finset ℕ} {x y : ℕ} (hx : x ∈ B) (hy : y ∉ B) (h : y < x) :
    hookLength (ofBetaSet B) (beadsAbove B x, gapsBelow B y) = x - y := by
  unfold hookLength
  dsimp only
  rw [rowLen_ofBetaSet hx, colLen_ofBetaSet hy]
  have h₁ := gapsBelow_add B x
  have h₂ := gapsBelow_add B y
  have h₃ := beadsAbove_add hy
  have h₄ := beadsAbove_add_one hx
  have h₅ := gapsBelow_lt hy h
  have h₆ := beadsAbove_lt hx h
  omega

private theorem injOn_beadGapPairs (B : Finset ℕ) :
    Set.InjOn (fun c : ℕ × ℕ ↦ (beadsAbove B c.1, gapsBelow B c.2)) (beadGapPairs B) := by
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
  obtain ⟨hx, -, hy⟩ := mem_beadGapPairs.mp (mem_coe.mp hxy)
  obtain ⟨hx', -, hy'⟩ := mem_beadGapPairs.mp (mem_coe.mp hxy')
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (beadsAbove_injOn B hx hx' h₁) (gapsBelow_injOn B hy hy' h₂)

/-- **Hook lengths and bead–gap differences.** For every finite set `B` of natural numbers, the
multiset of the hook lengths of the cells of the Young diagram of `B` is the multiset of the
differences `x - y`, over all pairs of natural numbers `x ∈ B` and `y ∉ B` with `y < x`. -/
theorem map_hookLength_ofBetaSet (B : Finset ℕ) :
    (ofBetaSet B).cells.val.map (hookLength (ofBetaSet B)) =
      (beadGapPairs B).val.map fun c ↦ c.1 - c.2 := by
  change ((beadGapPairs B).image fun c ↦ (beadsAbove B c.1, gapsBelow B c.2)).val.map _ = _
  rw [image_val_of_injOn (injOn_beadGapPairs B), Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
  obtain ⟨hx, h, hy⟩ := mem_beadGapPairs.mp hxy
  exact hookLength_ofBetaSet hx hy h

private theorem sum_card_lt (B : Finset ℕ) : ∑ x ∈ B, #{z ∈ B | z < x} = (#B).choose 2 := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hs : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [sum_insert hs, card_insert_of_notMem hs, Nat.choose_succ_succ' (#s) 1,
      Nat.choose_one_right, ← ih]
    congr 1
    · congr 1
      ext z
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hz, h⟩ ↦ hz.resolve_left h.ne, fun hz ↦ ⟨Or.inr hz, ha z hz⟩⟩
    · refine sum_congr rfl fun x hx ↦ ?_
      congr 1
      ext z
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz.resolve_left (h.trans (ha x hx)).ne, h⟩,
        fun ⟨hz, h⟩ ↦ ⟨Or.inr hz, h⟩⟩

/-- **Number of cells of the Young diagram of a beta-set.** For every finite set `B` of `m`
natural numbers, the number of cells of the Young diagram of `B` plus the binomial coefficient
`m.choose 2` equals the sum of the members of `B`. -/
theorem card_ofBetaSet_add_choose (B : Finset ℕ) :
    (ofBetaSet B).card + (#B).choose 2 = ∑ x ∈ B, x := by
  have h : (ofBetaSet B).card = ∑ x ∈ B, gapsBelow B x := by
    refine (card_image_of_injOn (injOn_beadGapPairs B)).trans ?_
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := B)
      fun c h ↦ (mem_beadGapPairs.mp (mem_coe.mp h)).1]
    refine sum_congr rfl fun x hx ↦ ?_
    refine card_nbij' (fun c ↦ c.2) (fun y ↦ (x, y)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨x', y⟩ h
      obtain ⟨h', rfl⟩ := mem_filter.mp (mem_coe.mp h)
      obtain ⟨-, h', hy⟩ := mem_beadGapPairs.mp h'
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr h', hy⟩)
    · intro y hy
      obtain ⟨h, hy⟩ := mem_filter.mp (mem_coe.mp hy)
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_beadGapPairs.mpr ⟨hx, mem_range.mp h, hy⟩, rfl⟩)
    · rintro ⟨x', y⟩ h
      obtain ⟨-, rfl⟩ := mem_filter.mp (mem_coe.mp h)
      rfl
  rw [h, ← sum_card_lt, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ gapsBelow_add B x

/-- **Number of rows of the Young diagram of a beta-set.** For every finite set `B` of natural
numbers with `0 ∉ B`, the first column of the Young diagram of `B` has as many cells as `B` has
members. -/
theorem colLen_zero_ofBetaSet {B : Finset ℕ} (h0 : 0 ∉ B) : (ofBetaSet B).colLen 0 = #B := by
  have h := colLen_ofBetaSet h0
  have h' := beadsAbove_add h0
  rw [show gapsBelow B 0 = 0 by simp [gapsBelow]] at h
  rw [h]
  simpa using h'

end YoungDiagram
