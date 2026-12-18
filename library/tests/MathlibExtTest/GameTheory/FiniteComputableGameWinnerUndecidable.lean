/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FiniteComputableGameWinnerUndecidable

/-! # Tests for undecidability of deciding the winner of a finite game -/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FiniteComputableGameWinnerUndecidable

open Encodable Nat.Partrec
open MathlibExt.GameTheory
open MathlibExt.SetTheory.Determinacy

-- A two-move game where player I wins by opening with `0`.
private def openZero : FiniteComputableGame where
  moves := 2
  moves_pos := by decide
  winner x := decide (x 0 = 0)
  winner_computable :=
    (Primrec.eq.comp (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 2)))
      (Primrec.const (0 : ℕ))).decide.to_comp

example : openZero.FirstWins := by
  refine ⟨fun _ => 0, fun s hs => ?_⟩
  have h : s 0 = 0 := hs 0 (by decide) (by decide)
  change decide (s 0 = 0) = true
  simp [h]

-- A two-move game where player I loses: winning depends only on player II's reply.
private def replyZero : FiniteComputableGame where
  moves := 2
  moves_pos := by decide
  winner x := decide (x 1 = 0)
  winner_computable :=
    (Primrec.eq.comp (Primrec.fin_app.comp Primrec.id (Primrec.const (1 : Fin 2)))
      (Primrec.const (0 : ℕ))).decide.to_comp

example : ¬ replyZero.FirstWins := by
  rintro ⟨σ, hσ⟩
  have hfollow : replyZero.FollowsBefore 0 σ (fun n => if n = 0 then σ [] else 1) := by
    intro n hn hk
    have hmoves : replyZero.moves = 2 := rfl
    have hn0 : n = 0 := by omega
    subst hn0
    have hh : history (fun n => if n = 0 then σ [] else 1) 0 = [] :=
      List.length_eq_zero_iff.mp (length_history _ _)
    simp [hh]
  have hmem := hσ _ hfollow
  change decide (1 = 0) = true at hmem
  simp at hmem

/-- Every candidate decider fails on some game description. -/
theorem every_candidate_fails (d : Code) :
    ∃ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ, c.eval (encode x) = Part.some (encode (G.winner x))) ∧
        ∀ b : Bool, d.eval (encode (G.moves, c)) = Part.some (encode b) →
          ¬ (b = true ↔ G.FirstWins) := by
  by_contra h
  have hdec : ∀ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ, c.eval (encode x) = Part.some (encode (G.winner x))) →
        ∃ b : Bool, d.eval (encode (G.moves, c)) = Part.some (encode b) ∧
          (b = true ↔ G.FirstWins) := by
    intro G c hc
    by_contra hc'
    exact h ⟨G, c, hc, fun b hb hT => hc' ⟨b, hb, hT⟩⟩
  exact no_partial_decider_firstWins ⟨d, hdec⟩

/-- The always-false program fails, so some described game is won by player I. -/
theorem exists_winning_described :
    ∃ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ, c.eval (encode x) = Part.some (encode (G.winner x))) ∧
        G.FirstWins := by
  obtain ⟨G, c, hc, hfail⟩ := every_candidate_fails (Code.const (encode false))
  have hfalse : (Code.const (encode false)).eval (encode (G.moves, c)) =
      Part.some (encode false) :=
    Code.eval_const _ _
  have hnb := hfail false hfalse
  have hw : G.FirstWins := by
    by_contra hw'
    exact hnb ⟨fun hb => absurd hb (by decide), fun hw => absurd hw hw'⟩
  exact ⟨G, c, hc, hw⟩

/-- The always-true program fails, so some described game is lost by player I. -/
theorem exists_losing_described :
    ∃ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ, c.eval (encode x) = Part.some (encode (G.winner x))) ∧
        ¬ G.FirstWins := by
  obtain ⟨G, c, hc, hfail⟩ := every_candidate_fails (Code.const (encode true))
  have htrue : (Code.const (encode true)).eval (encode (G.moves, c)) =
      Part.some (encode true) :=
    Code.eval_const _ _
  have hnb := hfail true htrue
  have hw : ¬ G.FirstWins := fun hw => hnb ⟨fun _ => hw, fun _ => rfl⟩
  exact ⟨G, c, hc, hw⟩

end MathlibExtTest.GameTheory.FiniteComputableGameWinnerUndecidable
