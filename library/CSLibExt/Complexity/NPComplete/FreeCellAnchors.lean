/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellShortPlans
public import CSLibExt.Complexity.NPComplete.FreeCellVerify

/-!
# Fixed prefixes and mobile cards in reversible FreeCell play

If a pile has a mismatch, even the card immediately above the last mismatch cannot move
without lowering the potential. The fixed prefix includes this card. The remaining cards
in play are the mobile inventory, independent of how they are distributed among piles and cells.
Within each matching run, colour changes at every rank, so the lane is constant.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List

/- Colour exclusive-or rank parity. -/
def lane (x : Card) : Bool := xor (decide (x.1 < 2)) (decide (x.2 % 2 = 1))

theorem matchPair_iff_lane (x y : Card) :
    MatchPair x y ↔ lane x = lane y ∧ x.2 + 1 = y.2 := by
  by_cases h : x.2 + 1 = y.2
  · have ho : y.2 % 2 = 1 ↔ x.2 % 2 ≠ 1 := by omega
    by_cases hx : x.1 < 2 <;> by_cases hy : y.1 < 2 <;> by_cases hp : x.2 % 2 = 1 <;>
      simp [MatchPair, IsRed, lane, h, ho, hx, hy, hp]
  · simp [MatchPair, h]

/- The core together with the card immediately above it, or nothing if the core is empty. -/
def fixedPart (p : List Card) : List Card :=
  if core p = [] then [] else p.take ((core p).length + 1)

/- The nonempty fixed prefixes of the tableau piles. -/
def fixedParts (T : List (List Card)) : List (List Card) :=
  (T.map fixedPart).filter (· ≠ [])

/- The in-play inventory after removing the cards of the fixed prefixes. -/
def mobileCards (s : State) : List Card := (cardsOf s).diff (fixedParts s.1).flatten

theorem fixedPart_concat_match {q : List Card} {x : Card} (h : Matches x q) :
    fixedPart (q ++ [x]) = fixedPart q := by
  have hr : 0 < runLen q.reverse := by
    obtain ⟨b, y, rfl, -, -⟩ := h
    rw [reverse_append, reverse_singleton, singleton_append]
    cases b.reverse with
    | nil => exact Nat.zero_lt_one
    | cons z l => simp only [runLen]; split <;> omega
  have hl : (core q).length + 1 ≤ q.length := by
    have := runLen_le q.reverse
    rw [length_reverse] at this
    rw [core, length_take]
    omega
  simp only [fixedPart, core_concat_match h, take_append_of_le_length hl]

private theorem fixedParts_pickup {s t : State} {x : Card} (h : Pickup s x t)
    (he : pot t + 1 = pot s) : fixedParts t.1 = fixedParts s.1 := by
  obtain ⟨T, F⟩ := s
  rcases h with ⟨A, B, hT, rfl⟩ | ⟨P, Q, hT, rfl⟩ | ⟨P, Q, b, hb, hT, rfl⟩
  · rfl
  · simp only at hT; subst hT
    simp [fixedParts, fixedPart, core_single, filter_append]
  · simp only at hT; subst hT
    have hm : Matches x b := matches_of_nm hb (by
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton] at he
      omega)
    simp only [fixedParts, map_append, map_cons, fixedPart_concat_match hm]

private theorem rev_inventories {i : FreeCellInstance} {s s' : State} (h : Rev i s s') :
    fixedParts s'.1 = fixedParts s.1 ∧ (cardsOf s').Perm (cardsOf s) := by
  obtain ⟨⟨x, t, hp, hd⟩, hpot⟩ := h
  have := pot_pickup hp
  have := pot_drop hd
  have hp' := pickup_of_drop hd (by rintro rfl; omega)
  exact ⟨(fixedParts_pickup hp' (by omega)).symm.trans (fixedParts_pickup hp (by omega)),
    (pickup_keeps hp').1.symm.trans (pickup_keeps hp).1⟩

theorem fixedParts_rev {i : FreeCellInstance} {s s' : State} (h : Rev i s s') :
    (fixedParts s'.1).Perm (fixedParts s.1) := by
  rw [(rev_inventories h).1]

theorem mobileCards_rev {i : FreeCellInstance} {s s' : State} (h : Rev i s s') :
    (mobileCards s').Perm (mobileCards s) := by
  obtain ⟨hfixed, hcards⟩ := rev_inventories h
  unfold mobileCards
  rw [hfixed]
  exact hcards.diff (Perm.refl _)

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
