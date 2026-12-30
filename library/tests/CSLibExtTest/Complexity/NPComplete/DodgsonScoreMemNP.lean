/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DodgsonScoreMemNP

/-!
# DODGSON SCORE NP membership tests

The tests decide an instance whose candidate already beats the other one without a switch, the
instances without voters on one and on two candidates, and three malformed instances (a bound of
`0`, a voter's list that is not a permutation of the candidates, a candidate that does not
exist), and they extract the verifier that NP membership provides and read it on the first and
the fourth of them. One voter needing one switch, two voters with a bound of one, and an
undecodable bit string are among the tests of `CSLibExtTest.Complexity.NPComplete.DodgsonScoreDefs`.
`accepts_encoding` and `zeroFirst` are copies of the private declarations of these names there,
the proof of `alreadyWins_accepted` is adapted from its test of one voter needing one switch, and
the last test from the last test of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DodgsonScoreMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DodgsonScore
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

private theorem accepts_encoding (i : DodgsonScoreInstance) :
    dodgsonScoreDec (bitEncode i) = true ↔ WellFormed i ∧ DodgsonScoreFeasible i := by
  simp [dodgsonScoreDec, bitDecode_bitEncode]

/-- The order `0 ≻ 1` on two candidates. -/
private def zeroFirst : MathlibExt.Order.StrictTotalOrder (Fin 2) where
  lt a b := a.1 < b.1
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total {a b} h := by
    have : a.1 ≠ b.1 := fun e => h (Fin.ext e)
    omega

-- One voter ranks `0 ≻ 1`: candidate `0` is already the Condorcet winner.
private abbrev alreadyWins : DodgsonScoreInstance := (2, 0, [[0, 1]], 1)

private theorem alreadyWins_accepted : dodgsonScoreDec (bitEncode alreadyWins) = true := by
  change dodgsonScoreDec (bitEncode ((2, 0, [[0, 1]], 1) : DodgsonScoreInstance)) = true
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [], by decide,
    by decide, (fun _ => zeroFirst : Profile (Fin 2) (Fin 1)), ?_, ?_⟩
  · intro v a b
    change a.1 < b.1 ↔ _
    revert v a b
    decide
  · intro a d ha hd
    obtain rfl : a = 0 := Fin.ext ha
    obtain rfl : d = 1 := by
      obtain ⟨_ | _ | d, hd'⟩ := d
      · exact absurd rfl hd
      · rfl
      · omega
    unfold MajorityPrefers
    rw [Fintype.card_fin]
    refine Nat.lt_of_lt_of_le (m := 2 * 1) (by decide)
      (Nat.mul_le_mul_left 2 (Finset.card_pos.2 ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩))
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_lt_one⟩

-- Without voters, a lone candidate has no other candidate to beat.
example : dodgsonScoreDec (bitEncode ((1, 0, [], 1) : DodgsonScoreInstance)) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [], by decide, by decide,
    fun v => v.elim0, fun v => v.elim0, ?_⟩
  intro a d _ hd
  exact absurd (Subsingleton.elim d a) hd

-- Without voters, candidate `0` beats candidate `1` by no majority.
example : dodgsonScoreDec (bitEncode ((2, 0, [], 1) : DodgsonScoreInstance)) = false := by
  cases h : dodgsonScoreDec (bitEncode ((2, 0, [], 1) : DodgsonScoreInstance)) with
  | false => rfl
  | true =>
    obtain ⟨-, S, -, -, R, -, hwin⟩ := (accepts_encoding _).1 h
    have hmaj := hwin 0 1 rfl (by decide)
    have h0 : ∀ T : List (ℕ × ℕ), T.foldl applySwitch ([] : List (List ℕ)) = [] := by
      intro T
      induction T with
      | nil => rfl
      | cons t T ih => simpa [applySwitch] using ih
    have hn : (S.foldl applySwitch ([] : List (List ℕ))).length = 0 := by rw [h0]; rfl
    have hc := Finset.card_le_univ (supporters R 0 1)
    unfold MajorityPrefers at hmaj
    rw [Fintype.card_fin] at hc hmaj
    dsimp only at hc hmaj
    omega

-- A bound of `0`, a voter's list that is not a permutation of the candidates, and a candidate that
-- does not exist make an instance malformed.
private abbrev boundZero : DodgsonScoreInstance := (2, 0, [[0, 1]], 0)

private theorem boundZero_rejected : dodgsonScoreDec (bitEncode boundZero) = false := by
  simp [dodgsonScoreDec, bitDecode_bitEncode, WellFormed]

example : dodgsonScoreDec (bitEncode ((2, 0, [[0, 0]], 1) : DodgsonScoreInstance)) = false := by
  simp only [dodgsonScoreDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hperm, -⟩, -⟩
  exact absurd (hperm [0, 0] (List.mem_singleton_self _)) (by decide)

example : dodgsonScoreDec (bitEncode ((2, 2, [[0, 1]], 1) : DodgsonScoreInstance)) = false := by
  simp [dodgsonScoreDec, bitDecode_bitEncode, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode alreadyWins).length ∧
      R (bitEncode alreadyWins, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode boundZero).length →
      R (bitEncode boundZero, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := dodgsonScore_mem_NP
  refine ⟨p, R, hR, (h _).mp alreadyWins_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode boundZero, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [boundZero_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DodgsonScoreMemNP
