/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership

/-!
# COMBINATORIAL AUCTION WINNER DETERMINATION membership tests

The verifier that NP membership provides accepts a bounded certificate for an instance whose
disjoint bids `{0, 1}` and `{2}` raise `8`. It rejects every bounded certificate when the target
is `9`, when a bid lists an item twice, when a bid names an item outside the item set, and on a
truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination

/-- The distinctness check compares decoded items: two encodings of `2` below `3` still
represent a duplicate. -/
example : gcOK [true, true]
    (([[false], [false, true]].map MetaMathlibExt.BitstringEncoding.delimit).flatten) = false := by
  rw [Bool.eq_false_iff, Ne, gcOK_frames]
  decide

/-- Three items and the bids `{0, 1}` for `5`, `{1, 2}` for `4` and `{2}` for `3`. -/
private abbrev bids : List (List ℕ × ℕ) := [([0, 1], 5), ([1, 2], 4), ([2], 3)]

private theorem accepts_encoding (i : CombinatorialAuctionWinnerDeterminationInstance) :
    combinatorialAuctionWinnerDeterminationDec (bitEncode i) = true ↔
      WellFormed i ∧ CombinatorialAuctionWinnerDeterminationFeasible i := by
  simp [combinatorialAuctionWinnerDeterminationDec, bitDecode_bitEncode]

/-- The disjoint bids `{0, 1}` and `{2}` raise `8`. -/
private theorem raises_eight : combinatorialAuctionWinnerDeterminationDec (bitEncode
    ((3, bids, 8) : CombinatorialAuctionWinnerDeterminationInstance)) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, {0, 2}, ?_, by decide⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | decide

/-- No set of pairwise disjoint bids raises `9`: the best is `5 + 3 = 8`. -/
private theorem not_nine : combinatorialAuctionWinnerDeterminationDec (bitEncode
    ((3, bids, 9) : CombinatorialAuctionWinnerDeterminationInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, W, hW, hK⟩
  have key : ∀ W : Finset (Fin 3),
      (∀ a ∈ W, ∀ b ∈ W, a ≠ b → Disjoint (bids.get a).1.toFinset (bids.get b).1.toFinset) →
        ∑ j ∈ W, (bids.get j).2 < 9 := by decide
  exact absurd hK (Nat.not_le.2 (key W fun a ha b hb hab => hW ha hb hab))

/-- A bid that lists item `0` twice makes the instance malformed. -/
private theorem repeated_item : combinatorialAuctionWinnerDeterminationDec (bitEncode
    ((3, [([0, 0], 5)], 1) : CombinatorialAuctionWinnerDeterminationInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd (h _ List.mem_cons_self).1 (by decide)

/-- Item `3` is not one of the items `0, 1, 2`, so the instance is malformed. -/
private theorem item_out_of_range : combinatorialAuctionWinnerDeterminationDec (bitEncode
    ((3, [([3], 5)], 1) : CombinatorialAuctionWinnerDeterminationInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd ((h _ List.mem_cons_self).2 3 List.mem_cons_self) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
private theorem truncated : combinatorialAuctionWinnerDeterminationDec [true] = false := by
  have h : bitDecode (α := CombinatorialAuctionWinnerDeterminationInstance) [true] = none := rfl
  simp [combinatorialAuctionWinnerDeterminationDec, h]

/-- The verifier given by `combinatorialAuctionWinnerDetermination_mem_NP` accepts a bounded
certificate for the yes-instance and rejects every bounded certificate of the no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, bids, 8) : CombinatorialAuctionWinnerDeterminationInstance)).length ∧
      R (bitEncode ((3, bids, 8) : CombinatorialAuctionWinnerDeterminationInstance), w) = true) ∧
    ∀ x ∈ [bitEncode ((3, bids, 9) : CombinatorialAuctionWinnerDeterminationInstance),
        bitEncode ((3, [([0, 0], 5)], 1) : CombinatorialAuctionWinnerDeterminationInstance),
        bitEncode ((3, [([3], 5)], 1) : CombinatorialAuctionWinnerDeterminationInstance), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := combinatorialAuctionWinnerDetermination_mem_NP
  refine ⟨p, R, hR, (h _).mp raises_eight, fun x hx w hw => ?_⟩
  have hno : combinatorialAuctionWinnerDeterminationDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [not_nine, repeated_item, item_out_of_range, truncated]
  cases hr : R (x, w) with
  | false => rfl
  | true =>
    have ha := (h x).mpr ⟨w, hw, hr⟩
    rw [hno] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership
