/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Clustering.CCCMaxNodes
public import Mathlib.Data.Set.Function

/-!
# Bijections between suffix tree nodes and contiguous-column coherent biclusters
-/

public section

namespace Cslib.Bioinformatics.CCC

/-- For a matrix over a finite alphabet with decidable equality, decoding the nonroot internal
nodes of the column-tagged, row-terminated suffix tree gives a bijection onto the row- and
right-maximal coherent rectangles of positive width with at least two rows. The rows are the
leaf row IDs and the half-open interval starts at the first column tag and has the path label's
length. A branch is a MaxNode exactly when its rectangle cannot extend one column left with
the same rows. Decoding restricts to a bijection from MaxNodes onto the globally maximal such
rectangles. The alphabet is finite as in the statement; only equality is needed for decoding.

Source: [Madeira SC, Oliveira AL, *A polynomial time biclustering algorithm for finding approximate
expression patterns in gene expression time series*, Algorithms Mol Biol (2009), PMCID PMC2709627
(Definitions 1–7, Lemmas 1–3 and Theorem 1)][madeiraOliveira2009biclustering]
(not read; unverified). -/
theorem decode_bijOn_branches_and_maxNodes {R C : ℕ} {α : Type*} [_finite : Finite α]
    [DecidableEq α] (A : Fin R → Fin C → α) :
    Set.BijOn (decode A) ↑(branchLabels A) {x | RightClosed A x} ∧
    (∀ p ∈ branchLabels A, p ∈ maxNodes A ↔
      (0 < (decode A p).first →
        ¬ Coherent A {decode A p with first := (decode A p).first - 1})) ∧
    Set.BijOn (decode A) ↑(maxNodes A) {x | Maximal A x} := by
  have branches : Set.BijOn (decode A) ↑(branchLabels A) {x | RightClosed A x} :=
    ⟨fun p hp => (rightClosed_iff A _).mpr ⟨p, hp, rfl⟩, decode_injOn A,
      fun x hx => (rightClosed_iff A x).mp hx⟩
  have sub : maxNodes A ⊆ branchLabels A := Finset.filter_subset ..
  have inj : Set.InjOn (decode A) ↑(maxNodes A) := (decode_injOn A).mono sub
  -- On a right-closed rectangle, the only remaining step is to add the preceding column.
  have left {x : Rectangle R} (hx : RightClosed A x) : Maximal A x ↔
      (0 < x.first → ¬ Coherent A {x with first := x.first - 1}) := by
    rw [maximal_iff_no_step]
    refine ⟨fun h => h.2.2.1, fun h => ⟨hx.1, ?_, h, ?_⟩⟩
    · intro i hi hy
      have he := congrArg Rectangle.rowIds (hx.2 _ hy (Finset.subset_insert ..) rfl le_rfl)
      exact hi (he ▸ Finset.mem_insert_self i x.rowIds)
    · intro hy
      have he := congrArg Rectangle.stop (hx.2 _ hy (by rfl) rfl (Nat.le_succ _))
      exact Nat.succ_ne_self _ he
  have maps : Set.MapsTo (decode A) ↑(maxNodes A) {x | Maximal A x} := by
    intro p hp
    have hb := sub hp
    have hx : RightClosed A (decode A p) := branches.mapsTo hb
    apply (left hx).mpr
    intro pos hy
    let x := decode A p
    let k : Fin C := ⟨x.first - 1, lt_of_le_of_lt (Nat.sub_le ..) (hx.1.2.1.trans_le hx.1.2.2.1)⟩
    obtain ⟨i, hi, _, _, _⟩ := Finset.one_lt_card.mp hx.1.1
    have extend : canPrepend A p := by
      refine (canPrepend_iff A hb).mpr ⟨k, (Nat.sub_add_cancel pos).symm, A i k, ?_⟩
      intro j hj
      exact hy.2.2.2 j hj i hi k le_rfl ((Nat.sub_le ..).trans_lt hx.1.2.1)
    obtain ⟨u, link, eq⟩ := (equal_incoming_iff A hb).mpr extend
    exact ((Finset.mem_filter.mp hp).2 u link.1 link.2.2).ne eq
  -- The image is already contained in the maximal rectangles and has their full cardinality.
  have image : (maxNodes A).image (decode A) = maximalRectangles A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_maximalRectangles_iff A _).mpr (maps hp)
    · rw [Finset.card_image_of_injOn inj, card_maximalRectangles]
  have onto : Set.SurjOn (decode A) ↑(maxNodes A) {x | Maximal A x} := by
    intro x hx
    have h := (mem_maximalRectangles_iff A x).mpr hx
    rw [← image] at h
    exact Finset.mem_image.mp h
  refine ⟨branches, ?_, maps, inj, onto⟩
  intro p hp
  rw [← left (branches.mapsTo hp)]
  refine ⟨fun h => maps h, fun h => ?_⟩
  obtain ⟨q, hq, eq⟩ := onto h
  exact (decode_injOn A (sub hq) hp eq) ▸ hq

end Cslib.Bioinformatics.CCC
