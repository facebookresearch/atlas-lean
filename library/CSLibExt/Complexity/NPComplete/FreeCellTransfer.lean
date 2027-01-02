/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellShortPlans
import Mathlib.Data.List.Induction

/-!
# Certified transfers in reversible FreeCell play

A transfer moves a run of named cards as a unit while restoring the scratch piles and cells.
The rules below justify a transfer by using vacant cells, making and undoing a scratch move,
setting aside an unused position, or parking the upper part on a third pile. In the last case the
same proof for the upper part applies both when parking it and when retrieving it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

-- A reserved but empty position does not contribute an empty pile to the tableau.
def slot (p : List Card) : List (List Card) := if p = [] then [] else [p]

-- The two reserved positions come first; U contains the other piles outside the scratch state.
def transferState (P Q : List Card) (U : List (List Card)) (W : State) : State :=
  (slot P ++ slot Q ++ U ++ W.1, W.2)

-- The two equalities of mismatch counts require that the run matches internally and that
-- its bottom card can be placed on either base. The width charges both positions, even
-- when empty. No inventory or reachability condition on the context is needed for soundness.
def Transfer (i : FreeCellInstance) (C : List Card) (W : State) (q c : ℕ) : Prop :=
  ∀ (P Q : List Card) (U : List (List Card)), U.length + 2 + q ≤ i.2.1 → W.1.length ≤ q →
    W.2.length ≤ c → c ≤ i.2.2.1 → C ≠ [] → nm (P ++ C) = nm P → nm (Q ++ C) = nm Q →
    ∃ t, ReflTransGen (Rev i) (transferState (P ++ C) Q U W) t ∧
      Equiv (transferState P (Q ++ C) U W) t

variable {i : FreeCellInstance} {C D E L P Q : List Card} {W W' W₀ : State} {q c : ℕ}

/-! ### Joining paths whose endpoints may be ordered differently -/

private def Arrives (i : FreeCellInstance) (s t : State) : Prop :=
  ∃ u, ReflTransGen (Rev i) s u ∧ Equiv t u

private theorem Arrives.one {s t : State} (h : Rev i s t) : Arrives i s t :=
  ⟨t, .single h, .refl _, .refl _⟩

private theorem Arrives.perm {s t : State} (h : Equiv s t) : Arrives i s t :=
  ⟨s, .refl, h.symm⟩

private theorem Arrives.trans {s t u : State} (h : Arrives i s t) (h' : Arrives i t u) :
    Arrives i s u := by
  obtain ⟨v, hv, ev⟩ := h
  obtain ⟨w, hw, ew⟩ := h'
  have sim : Arrives i s w := by
    clear ew
    induction hw with
    | refl => exact ⟨v, hv, ev⟩
    | tail _ hm ih =>
      obtain ⟨a, ha, ea⟩ := ih
      obtain ⟨b, eb, hm'⟩ := move_equiv ea hm.1
      exact ⟨b, ha.tail ⟨hm', (pot_equiv eb).symm.trans (hm.2.trans (pot_equiv ea))⟩, eb⟩
  obtain ⟨z, hz, ez⟩ := sim
  exact ⟨z, hz, ew.trans ez⟩

private theorem slot_length (P : List Card) : (slot P).length ≤ 1 := by
  unfold slot; split <;> simp

private theorem nm_le_append (P C : List Card) : nm P ≤ nm (P ++ C) := by
  induction C using reverseRecOn with
  | nil => simp
  | append_singleton D x ih =>
    rw [← append_assoc]
    exact ih.trans (nm_concat_le _ _)

private theorem nm_split (h : nm (P ++ (D ++ E)) = nm P) :
    nm (P ++ D) = nm P ∧ nm ((P ++ D) ++ E) = nm (P ++ D) := by
  rw [← append_assoc] at h
  have hd := le_antisymm ((nm_le_append (P ++ D) E).trans_eq h) (nm_le_append P D)
  exact ⟨hd, h.trans hd.symm⟩

/-! ### Parking all but the bottom card in cells -/

private theorem pot_transfer (P Q : List Card) (U : List (List Card)) (W : State) :
    pot (transferState P Q U W) = P.length + Q.length + nm P + nm Q + pot (U ++ W.1, W.2) := by
  have hf (p : List Card) : (slot p).flatten = p := by
    cases p <;> simp [slot]
  have hm (p : List Card) : ((slot p).map nm).sum = nm p := by
    cases p <;> simp [slot, nm]
  simp only [pot, transferState, flatten_append, length_append, map_append, sum_append, hf, hm]
  omega

private theorem pickup_source (P Q : List Card) (U : List (List Card)) (W : State) (x : Card) :
    Pickup (transferState (P ++ [x]) Q U W) x (transferState P Q U W) := by
  by_cases h : P = []
  · exact .inr (.inl ⟨[], slot Q ++ U ++ W.1, by simp [transferState, slot, h],
      by simp [transferState, slot, h]⟩)
  · exact .inr (.inr ⟨[], slot Q ++ U ++ W.1, P, h, by simp [transferState, slot],
      by simp [transferState, slot, h]⟩)

private theorem drop_destination {U : List (List Card)} {x : Card}
    (hu : U.length + 2 + W.1.length ≤ i.2.1) (hQ : nm (Q ++ [x]) = nm Q) :
    Drop i.2.1 i.2.2.1 (transferState P Q U W) x (transferState P (Q ++ [x]) U W) := by
  by_cases h : Q = []
  · refine .inr (.inl ⟨slot P, U ++ W.1, by simp [transferState, h, slot], ?_,
      by simp [transferState, h, slot]⟩)
    have := slot_length P
    simp only [transferState, h, show slot [] = [] from rfl, length_append, length_nil]
    omega
  · exact .inr (.inr (.inl ⟨slot P, U ++ W.1, Q, by simp [transferState, slot, h],
      matches_of_nm h hQ, by simp [transferState, slot]⟩))

theorem transfer_cells (h : C.length + W.2.length ≤ c + 1) : Transfer i C W q c := by
  induction C using reverseRecOn generalizing W with
  | nil => intro _ _ _ _ _ _ _ hn; exact (hn rfl).elim
  | append_singleton D x ih =>
    intro P Q U hu hw _ hc _ hP hQ
    have room : U.length + 2 + W.1.length ≤ i.2.1 := by omega
    by_cases hn : D = []
    · subst D
      simp only [nil_append] at hP hQ ⊢
      refine Arrives.one ⟨⟨x, transferState P Q U W, pickup_source P Q U W x,
        drop_destination room hQ⟩, ?_⟩
      simp only [pot_transfer, hP, hQ, length_append, length_singleton]; omega
    -- Park x in the first cell position. The induction restores it there, up to order.
    obtain ⟨hPD, hPx⟩ := nm_split hP
    obtain ⟨hQD, hQx⟩ := nm_split hQ
    simp only [length_append, length_singleton] at h
    have hd := List.length_pos_iff.2 hn
    let V : State := (W.1, x :: W.2)
    have hf : W.2.length < c := by omega
    have sub := ih (W := V) (by simp only [V, length_cons]; omega) P Q U hu hw hf hc hn hPD hQD
    rw [← append_assoc, ← append_assoc]
    refine Arrives.trans (Arrives.one ?_) (Arrives.trans sub (Arrives.one ?_))
    · refine ⟨⟨x, transferState (P ++ D) Q U W, pickup_source _ _ _ _ _,
        .inl ⟨[], W.2, rfl, lt_of_lt_of_le hf hc, rfl⟩⟩, ?_⟩
      rw [pot_transfer, pot_transfer, hPx]
      simp only [V, length_append, length_nil, pot, length_cons]
      omega
    · refine ⟨⟨x, transferState P (Q ++ D) U W, .inl ⟨[], W.2, rfl, rfl⟩,
        drop_destination room hQx⟩, ?_⟩
      rw [pot_transfer, pot_transfer, hQx]
      simp only [V, length_append, length_nil, pot, length_cons]
      omega

/-! ### Reversible moves in the scratch state -/

-- A move confined to the scratch state remains valid with unrelated piles in front.
-- This would fail for a foundation drop, which a potential-preserving move cannot use.
private theorem rev_prepend (V : List (List Card)) (hv : V.length + q ≤ i.2.1)
    (hc : c ≤ i.2.2.1) (h : Rev (i.1, q, c, []) W W') :
    Rev i (V ++ W.1, W.2) (V ++ W'.1, W'.2) := by
  obtain ⟨⟨x, t, hp, hd⟩, hpot⟩ := h
  have hn : W' ≠ t := by
    have := pot_pickup hp
    rintro rfl; omega
  refine ⟨⟨x, (V ++ t.1, t.2), ?_, ?_⟩, ?_⟩
  · rcases hp with ⟨A, B, hf, rfl⟩ | ⟨R, S, ht, rfl⟩ | ⟨R, S, b, hb, ht, rfl⟩
    · exact .inl ⟨A, B, hf, rfl⟩
    · exact .inr (.inl ⟨V ++ R, S, by simp [ht], by simp⟩)
    · exact .inr (.inr ⟨V ++ R, S, b, hb, by simp [ht], by simp⟩)
  · rcases hd with ⟨A, B, hf, hl, rfl⟩ | ⟨R, S, ht, hl, rfl⟩ | ⟨R, S, b, ht, hm, rfl⟩ |
        ⟨-, he⟩
    · exact .inl ⟨A, B, hf, lt_of_lt_of_le hl hc, rfl⟩
    · refine .inr (.inl ⟨V ++ R, S, by simp [ht], ?_, by simp⟩)
      change t.1.length < q at hl
      simp only [length_append]; omega
    · exact .inr (.inr (.inl ⟨V ++ R, S, b, by simp [ht], hm, by simp⟩))
    · exact (hn he).elim
  · simp only [pot, flatten_append, length_append, map_append, sum_append] at hpot ⊢
    omega

theorem transfer_scratch (h : Rev (i.1, q, c, []) W W') (h' : Transfer i C W' q c) :
    Transfer i C W q c := by
  intro P Q U hu hw hf hc hn hP hQ
  have hfit : Fits (i.1, q, c, []) W := ⟨hw, hf⟩
  have hfit' := fits_move hfit h.1
  have room (R S : List Card) : (slot R ++ slot S ++ U).length + q ≤ i.2.1 := by
    have := slot_length R
    have := slot_length S
    simp only [length_append]; omega
  have before := rev_prepend _ (room (P ++ C) Q) hc h
  have after := rev_prepend _ (room P (Q ++ C)) hc (rev_symm hfit h)
  exact Arrives.trans (Arrives.one before) (Arrives.trans
    (h' P Q U hu hfit'.1 hfit'.2 hc hn hP hQ) (Arrives.one after))

/-! ### Reserving a third position -/

-- The station can be left unused, including when it is an empty position.
theorem transfer_aside (hW : Equiv W (slot L ++ W₀.1, W₀.2)) (hw : W₀.1.length ≤ q)
    (h : Transfer i C W₀ q c) : Transfer i C W (q + 1) c := by
  intro P Q U hu _ hf hc hn hP hQ
  have room : (slot L ++ U).length + 2 + q ≤ i.2.1 := by
    have := slot_length L
    rw [length_append]; omega
  have perm (R S : List Card) :
      Equiv (transferState R S U W) (transferState R S (slot L ++ U) W₀) := by
    refine ⟨?_, hW.2⟩
    rw [perm_iff_count]; intro a
    have := perm_iff_count.1 hW.1 a
    simp only [transferState, count_append] at this ⊢
    omega
  have p := h P Q _ room hw (hW.2.length_eq ▸ hf) hc hn hP hQ
  exact Arrives.trans (Arrives.perm (perm _ _)) (Arrives.trans p (Arrives.perm (perm _ _).symm))

theorem transfer_split (hD : D ≠ []) (hE : E ≠ []) (hW : Equiv W (slot L ++ W₀.1, W₀.2))
    (hw : W₀.1.length ≤ q) (hL : nm (L ++ E) = nm L) (hd : Transfer i D W₀ q c)
    (he : Transfer i E W₀ q c) : Transfer i (D ++ E) W (q + 1) c := by
  intro P Q U hu _ hf hc _ hP hQ
  obtain ⟨hPD, hPE⟩ := nm_split hP
  obtain ⟨hQD, hQE⟩ := nm_split hQ
  have hc₀ : W₀.2.length ≤ c := hW.2.length_eq ▸ hf
  have room (R : List Card) : (slot R ++ U).length + 2 + q ≤ i.2.1 := by
    have := slot_length R
    rw [length_append]; omega
  -- P ++ D and L are the two bases for the first call on E; L and Q ++ D for the last.
  have first := he (P ++ D) L (slot Q ++ U) (room Q) hw hc₀ hc hE hPE hL
  have middle := hd P Q (slot (L ++ E) ++ U) (room _) hw hc₀ hc hD hPD hQD
  have last := he L (Q ++ D) (slot P ++ U) (room P) hw hc₀ hc hE hL hQE
  refine Arrives.trans (Arrives.perm ?_) (Arrives.trans first (Arrives.trans
    (Arrives.perm ?_) (Arrives.trans middle (Arrives.trans (Arrives.perm ?_)
      (Arrives.trans last (Arrives.perm ?_))))))
  · refine ⟨?_, hW.2⟩
    rw [perm_iff_count]; intro a
    have := perm_iff_count.1 hW.1 a
    simp only [transferState, append_assoc, count_append] at this ⊢
    omega
  · refine ⟨?_, .refl _⟩
    rw [perm_iff_count]; intro a
    simp only [transferState, count_append]; omega
  · refine ⟨?_, .refl _⟩
    rw [perm_iff_count]; intro a
    simp only [transferState, count_append]; omega
  · refine ⟨?_, hW.2.symm⟩
    rw [perm_iff_count]; intro a
    have := perm_iff_count.1 hW.1 a
    simp only [transferState, append_assoc, count_append] at this ⊢
    omega

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
