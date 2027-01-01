/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Glue

/-!
# Pieces in a common coordinate frame

The port imbalance is recorded as an integer-valued function of a test signal. Vanishing
on singleton signals gives equality of input and output multisets. This formulation lets
intermediate ports cancel without fixing an order on the lists of rectangles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

namespace Diagram

/-- Each piece uses a basic patch. -/
def Legal (L : List Piece) := ∀ b ∈ L, b.patch.Basic

/-- Every piece has a listed port code under the given signal. -/
def Allowed (s : Signal) (L : List Piece) := ∀ b ∈ L, b.code s ∈ b.patch.codes

/-- The signal covers the forced sites of every piece and gives it charge equal to its fee. -/
def Filled (s : Signal) (L : List Piece) := ∀ b ∈ L, Covers s b.forced ∧ b.fee = b.charge s

/-- The occupied input count minus the occupied output count, counting multiplicities. -/
def flux (s : Signal) (L : List Piece) : ℤ :=
  (pay s (L.flatMap Piece.inputs) : ℤ) - pay s (L.flatMap Piece.outputs)

/-- The flux for a fixed signal adds under concatenation of piece lists. -/
@[simp] theorem flux_append (s : Signal) (L R : List Piece) :
    flux s (L ++ R) = flux s L + flux s R := by
  simp only [flux, List.flatMap_append, pay_append, Int.natCast_add]
  omega

/-- If the flux vanishes for every signal, the lists of inputs and outputs agree up to
permutation. -/
theorem balanced_of_flux {L : List Piece} (h : ∀ s, flux s L = 0) : Balanced L := by
  rw [Balanced, List.perm_iff_count]
  intro z
  have hf := h (· == z)
  rw [List.count_eq_countP, List.count_eq_countP]
  unfold flux pay at hf
  omega

/-- A signal fills a list exactly when it covers the combined forced sites and attains every
fee. -/
theorem filled_iff (s : Signal) (L : List Piece) :
    Filled s L ↔ Covers s (L.flatMap Piece.forced) ∧ Tight L s := by
  constructor
  · intro hf
    refine ⟨fun z hz => ?_, fun b hb => (hf b hb).2⟩
    obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hz
    exact (hf b hb).1 z hg
  · rintro ⟨hc, ht⟩ b hb
    exact ⟨fun z hz => hc z (List.mem_flatMap.mpr ⟨b, hb, hz⟩), ht b hb⟩

end Diagram

namespace Frame

open Diagram

variable (u : Frame) (s : Signal) (L : List Piece)

/-- The combined cell list after carrying every piece is the original list mapped by the frame. -/
theorem carry_sites :
    (L.map u.carry).flatMap Piece.cells = (L.flatMap Piece.cells).map u.atSite := by
  simp only [List.flatMap_map, carry_cells, List.map_flatMap]

/-- The flux after carrying all pieces is the original flux for the pulled-back signal. -/
theorem carry_flux : flux s (L.map u.carry) = flux (s ∘ u.atSite) L := by
  simp only [flux, pay, List.flatMap_map, carry_inputs, carry_outputs, ← List.map_flatMap,
    List.countP_map]

/-- A signal gives allowed codes on the carried pieces exactly when its pullback does on the
original pieces. -/
theorem carry_allowed : Allowed s (L.map u.carry) ↔ Allowed (s ∘ u.atSite) L := by
  simp only [Allowed, List.forall_mem_map, Piece.code, carry_local]
  rfl

/-- A signal fills the carried pieces exactly when its pullback fills the original pieces. -/
theorem carry_filled : Filled s (L.map u.carry) ↔ Filled (s ∘ u.atSite) L := by
  simp only [Filled, List.forall_mem_map, Covers, carry_forced, Piece.charge, carry_local]
  rfl

/-- If a footprint is sound, its placement in any frame is sound. -/
theorem place_sound {F : Footprint} (h : F.Sound) : (F.place u.atSite).Sound := by
  refine ⟨h.1.map u.inj, ?_⟩
  intro z hl hb
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hl
  obtain ⟨b, hb', hf⟩ := List.mem_map.mp hb
  obtain ⟨v, flip⟩ := u
  cases flip
  · refine List.mem_map.mpr ⟨(a.1 + 1, a.2), h.2 _ ?_ ?_, ?_⟩
    · simpa only [left, add_sub_cancel_right, Prod.mk.eta] using ha
    · simp only [atSite, Prod.add_def, Bool.false_eq_true, ↓reduceIte, left, below,
        Prod.mk.injEq] at he hf
      have hq : below (a.1 + 1, a.2) = b := by apply Prod.ext <;> simp only [below] <;> omega
      rwa [hq]
    · simp only [left, atSite, Prod.add_def, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he ⊢
      apply Prod.ext <;> simp only <;> omega
  · refine List.mem_map.mpr ⟨(b.1 + 1, b.2), h.2 _ ?_ ?_, ?_⟩
    · simpa only [left, add_sub_cancel_right, Prod.mk.eta] using hb'
    · simp only [atSite, Prod.add_def, Prod.swap, ↓reduceIte, left, below,
        Prod.mk.injEq] at he hf
      have hq : below (b.1 + 1, b.2) = a := by apply Prod.ext <;> simp only [below] <;> omega
      rwa [hq]
    · simp only [below, atSite, Prod.add_def, Prod.swap, ↓reduceIte, Prod.mk.injEq] at hf ⊢
      apply Prod.ext <;> simp only <;> omega

end Frame

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
