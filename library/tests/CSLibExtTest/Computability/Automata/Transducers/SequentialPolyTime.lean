/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.SequentialPolyTime

/-!
# Tests: functions computed by sequential transducers

A transducer that uses every kind of output (initial, per letter and final, some of them empty)
between two different alphabets.
-/

open Cslib.Automata

-- On a word over `Bool`, write `0`, then `1` and `2` for each `true` and nothing for each `false`,
-- then `3` if the word has odd length.
private def marker : SequentialTransducer Bool Bool (Fin 4) where
  step q b := (!q, if b then [1, 2] else [])
  start := false
  accept := Set.univ
  initOut := [0]
  finalOut q := if q then [3] else []

private def mark (x : List Bool) : List (Fin 4) :=
  0 :: (x.flatMap fun b => if b then [1, 2] else []) ++ if x.length % 2 = 1 then [3] else []

example : mark [true, false, true] = [0, 1, 2, 1, 2, 3] := by decide

private theorem marker_run (x : List Bool) (q : Bool) :
    marker.runOut q x = (x.flatMap fun b => if b then [1, 2] else []) ∧
      marker.runState q x = (q ^^ decide (x.length % 2 = 1)) := by
  induction x generalizing q with
  | nil => simp [SequentialTransducer.runOut_nil, SequentialTransducer.runState_nil]
  | cons b x ih =>
    obtain ⟨h₁, h₂⟩ := ih (!q)
    refine ⟨?_, ?_⟩
    · rw [SequentialTransducer.runOut_cons, List.flatMap_cons]
      exact congrArg _ h₁
    · rw [SequentialTransducer.runState_cons]
      refine h₂.trans ?_
      rcases Nat.mod_two_eq_zero_or_one x.length with h | h <;>
        cases q <;> simp [h, Nat.add_mod]

/-- The function read off the transducer is polynomial-time computable on the words themselves. -/
example : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List (Fin 4) → List (Fin 4)) mark) := by
  refine marker.nonempty_computable fun x => ⟨trivial, ?_⟩
  obtain ⟨h₁, h₂⟩ := marker_run x marker.start
  rw [id, id, h₁, h₂]
  rcases Nat.mod_two_eq_zero_or_one x.length with h | h <;> simp [mark, marker, h]
