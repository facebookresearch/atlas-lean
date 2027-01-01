/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.ParityISequences
import Mathlib.Data.Fin.VecNotation

/-! Tests for `iSequences_detect_winner`: in a finite game with positive priorities, the player
who wins the play of two positional strategies is the one with an i-sequence above the threshold;
the constant play at a position of priority `2` contains i-sequences for Eve and none for Adam above
the threshold; and in a play with priorities `3, 2, 2, …`, two later visits form a 1-sequence. -/

namespace CSLibExtTest.Computability.Games.ParityISequences

open Cslib.Games Cslib.Games.ParityGame Cslib Filter

-- The winner of the play of two positional strategies is the player with an i-sequence above the
-- threshold.
example {V : Type*} [Fintype V] (G : ParityGame V) (hpos : ∀ v, 0 < G.priority v) {p : Player}
    (σ : G.PositionalStrategy p) (τ : G.PositionalStrategy p.opponent) (v : V) :
    G.WonBy p (outcome σ τ v) ↔ ∃ i m, ∃ times : Fin (2 ^ i) ↪o Fin m,
      2 * Fintype.card V < 2 ^ i ∧
        G.IsISequence p i (fun t : Fin m => outcome σ τ v t) times := by
  obtain ⟨hwinner, -, hloser⟩ :=
    iSequences_detect_winner.1 G p (outcome σ τ v) (outcome_isPlay σ τ v)
  constructor
  · intro hwin
    obtain ⟨m, times, h⟩ := (hwinner hpos).1 hwin (2 * Fintype.card V)
    exact ⟨_, m, times, Nat.lt_two_pow_self, h⟩
  · rintro ⟨i, m, times, hi, h⟩
    refine (wonBy_or_wonBy_opponent (fun v => Finset.le_sup (f := G.priority) (Finset.mem_univ v)) p
      _).resolve_right fun hlose => ?_
    exact hloser σ τ (outcome_conforms σ τ v) (outcome_conforms_opponent σ τ v) hlose i m times hi h

/-- One position of priority `2`, with a move to itself. -/
private def loopGame : ParityGame Unit where
  owner _ := .odd
  Move _ _ := True
  priority _ := 2
  serial v := ⟨v, trivial⟩

private def loopPlay : ωSequence Unit := ωSequence.const ()

-- Eve wins the constant play, so its prefixes contain i-sequences for her for every `i`.
example (i : ℕ) : ∃ m, ∃ times : Fin (2 ^ i) ↪o Fin m,
    loopGame.IsISequence .even i (fun t : Fin m => loopPlay t) times :=
  ((iSequences_detect_winner.1 loopGame .even loopPlay fun _ => trivial).1 fun _ => Nat.two_pos).1
    ⟨2, even_two, Frequently.of_forall fun _ => rfl, fun _ hm => hm.exists.choose_spec.ge⟩ i

-- No prefix of it contains an i-sequence for Adam with `2 ^ i > 2`: a loop would have an odd
-- largest priority, but `2` is the only priority.
example (i m : ℕ) (times : Fin (2 ^ i) ↪o Fin m) (hi : 2 < 2 ^ i) :
    ¬ loopGame.IsISequence .odd i (fun t : Fin m => loopPlay t) times := by
  intro h
  obtain ⟨s, t, hst, -, -, hmax⟩ :=
    (iSequences_detect_winner.1 loopGame .odd loopPlay fun _ => trivial).2.1 i m times (by simpa) h
  rw [show (Finset.Icc s t).sup (fun u => loopGame.priority (loopPlay u)) = 2 from
    Finset.sup_const (Finset.nonempty_Icc.2 hst.le) 2] at hmax
  exact absurd hmax (by decide)

/-- Two positions, `false` of priority `3` and `true` of priority `2`; every move goes to `true`. -/
private def descent : ParityGame Bool where
  owner _ := .even
  Move _ w := w = true
  priority v := if v then 2 else 3
  serial _ := ⟨true, rfl⟩

private def descentPlay : ωSequence Bool := ωSequence.cons false (ωSequence.const true)

-- Once the larger priority `3` is no longer visited, any two visits to priority `2` form a
-- 1-sequence for Eve; here the visits at times `1` and `4`, in the prefix of length `5`.
example : descent.IsISequence .even 1 (fun t : Fin 5 => descentPlay t)
    (OrderEmbedding.ofStrictMono ![1, 4] (by decide)) :=
  ((iSequences_detect_winner.1 descent .even descentPlay fun _ => rfl).1 (by decide)).2 2 1 rfl
    (fun t ht => by obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht; exact le_rfl) 1 5 _ (by decide)

end CSLibExtTest.Computability.Games.ParityISequences
