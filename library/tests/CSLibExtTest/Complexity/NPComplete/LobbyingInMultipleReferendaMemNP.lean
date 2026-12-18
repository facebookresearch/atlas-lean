/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LobbyingInMultipleReferendaMemNP

/-!
# LOBBYING IN MULTIPLE REFERENDA NP membership tests

The tests decide a yes-instance, a no-instance in which lobbying reaches only a tie, and an instance
whose budget is written in two ways, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.LobbyingInMultipleReferendaMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

-- Three voters on two issues, target `yes, no`, budget `1`: changing voter `0` to `yes, no` gives
-- `2 / 3` for `yes` on issue `0` and `2 / 3` for `no` on issue `1`.
private abbrev yes : LobbyingInMultipleReferendaInstance :=
  ([[false, true], [false, false], [true, true]], [true, false], 1)

private theorem yes_accepted : lobbyingInMultipleReferendaDec (bitEncode yes) = true := by
  classical
  simp only [lobbyingInMultipleReferendaDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0}, rfl,
    fun r j => if r = 0 then [true, false].getD j false
      else ([[false, true], [false, false], [true, true]].get r).getD j false, ?_, ?_⟩
  · intro r hr j
    simp only [Finset.mem_singleton] at hr
    simp [hr, vote, yes]
  · unfold target
    decide

-- Two voters voting `no` on one issue, target `yes`, budget `1`: lobbying one voter gives a tie,
-- which is not a strict majority.
private abbrev tie : LobbyingInMultipleReferendaInstance := ([[false], [false]], [true], 1)

private theorem tie_rejected : lobbyingInMultipleReferendaDec (bitEncode tie) = false := by
  classical
  rw [Bool.eq_false_iff, ne_eq]
  simp only [lobbyingInMultipleReferendaDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨-, S, hcard, F, hkeep, hmaj⟩
  have key : ∀ (r : Voter tie) (j : Issue tie), target tie j ≠ vote tie r j := by
    unfold vote target
    decide
  let j : Issue tie := ⟨0, by decide⟩
  have hsub : (Finset.univ.filter fun r => F r j = target tie j) ⊆ S := by
    intro r hr
    by_contra hrS
    have h₁ := hkeep r hrS j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hr] at h₁
    exact key r j h₁
  have h₁ := Finset.card_le_card hsub
  have h₂ : 2 < 2 * (Finset.univ.filter fun r => F r j = target tie j).card := hmaj j
  have h₃ : S.card = 1 := hcard
  omega

-- Three voters voting `no` on one issue, target `yes`, budget `2`: lobbying two voters gives
-- `2 / 3` for `yes`. The budget `2` is written canonically, and also as the one-bit payload
-- `false`, which the binary decoder reads as `2` too.
private abbrev two : LobbyingInMultipleReferendaInstance := ([[false], [false], [false]], [true], 2)

private theorem two_accepted : lobbyingInMultipleReferendaDec (bitEncode two) = true := by
  classical
  simp only [lobbyingInMultipleReferendaDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0, 1}, by decide,
    fun r _ => decide (r.1 < 2), ?_, ?_⟩
  · intro r hr j
    revert r j
    unfold vote
    decide
  · unfold target
    decide

example : lobbyingInMultipleReferendaDec
    (delimit (bitEncode two.1) ++ delimit (bitEncode two.2.1) ++ [false]) =
      lobbyingInMultipleReferendaDec (bitEncode two) := by
  have hd : bitDecode (α := LobbyingInMultipleReferendaInstance)
      (delimit (bitEncode two.1) ++ delimit (bitEncode two.2.1) ++ [false]) = some two := rfl
  simp only [lobbyingInMultipleReferendaDec, hd, bitDecode_bitEncode]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tie).length →
      R (bitEncode tie, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := lobbyingInMultipleReferenda_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode tie, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [tie_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.LobbyingInMultipleReferendaMemNP
