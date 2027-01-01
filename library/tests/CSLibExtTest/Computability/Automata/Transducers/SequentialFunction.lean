/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Transducers.SequentialFunction
import Mathlib.Tactic

/-! # Tests for sequential and subsequential functions -/

namespace Cslib.Automata

open LeftSequentialTransducer

variable {A B Q : Type*} [Finite Q]

/-! ### The extensions to words satisfy the defining equations -/

private theorem nextWord_nil (T : LeftSequentialTransducer A B Q) (q : Q) :
    T.nextWord q [] = some q := by
  simp [nextWord]

private theorem nextWord_append_singleton (T : LeftSequentialTransducer A B Q) (q : Q)
    (w : List A) (a : A) :
    T.nextWord q (w ++ [a]) = (T.nextWord q w).bind fun p ↦ T.next p a := by
  simp [nextWord]

private theorem outputWord_nil (T : LeftSequentialTransducer A B Q) (q : Q) :
    T.outputWord q [] = some [] := by
  simp [outputWord]

private theorem outputWord_append_singleton (T : LeftSequentialTransducer A B Q) (q : Q)
    (w : List A) (a : A) :
    T.outputWord q (w ++ [a]) = (T.outputWord q w).bind fun y ↦
      (T.nextWord q w).bind fun p ↦ (T.output p a).map fun z ↦ y ++ z := by
  simp [outputWord]

/-! ### A one-state transducer that doubles every letter -/

/-- One state; every letter `a` is read with output `a a`. -/
private def doubler : LeftSequentialTransducer ℕ ℕ Unit where
  next _ _ := some ()
  output _ a := some [a, a]
  start := ()
  isSome_next_iff _ _ := by simp

private theorem doubler_nextWord (w : List ℕ) : doubler.nextWord () w = some () := by
  induction w using List.reverseRecOn with
  | nil => exact nextWord_nil _ _
  | append_singleton w a ih =>
    rw [nextWord_append_singleton, ih]
    rfl

-- Doubling every letter is a sequential function.
example : IsSequential fun w : List ℕ ↦ some (w.flatMap fun a ↦ [a, a]) := by
  refine ⟨Unit, inferInstance, doubler, funext fun w ↦ ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact outputWord_nil _ _
  | append_singleton w a ih =>
    rw [realize, outputWord_append_singleton] at *
    rw [ih, doubler_nextWord]
    simp [doubler]

/-! ### A partial transducer: no output on the letter `0` -/

/-- One state; every nonzero letter `a` is read with output `a`, and `0` cannot be read. -/
private def noZero : LeftSequentialTransducer ℕ ℕ Unit where
  next _ a := if a = 0 then none else some ()
  output _ a := if a = 0 then none else some [a]
  start := ()
  isSome_next_iff _ a := by by_cases h : a = 0 <;> simp [h]

-- The realized function is undefined on the word `0`.
example : noZero.realize [0] = none := by
  rw [realize, show ([0] : List ℕ) = [] ++ [0] from rfl, outputWord_append_singleton,
    outputWord_nil, nextWord_nil]
  simp [noZero]

-- It is defined on the word `1`, with output `1`.
example : noZero.realize [1] = some [1] := by
  rw [realize, show ([1] : List ℕ) = [] ++ [1] from rfl, outputWord_append_singleton,
    outputWord_nil, nextWord_nil]
  simp [noZero]

/-! ### A subsequential transducer with a final output -/

/-- One state; every letter is copied, and the final output is `0`. -/
private def endMarker : SubsequentialTransducer ℕ ℕ Unit where
  next _ _ := some ()
  output _ a := some [a]
  start := ()
  isSome_next_iff _ _ := by simp
  finalOutput _ := some [0]

-- The final output is appended: the word `1` is mapped to `1 0`.
example : endMarker.realize [1] = some [1, 0] := by
  rw [SubsequentialTransducer.realize, show ([1] : List ℕ) = [] ++ [1] from rfl,
    outputWord_append_singleton, outputWord_nil, nextWord_append_singleton, nextWord_nil]
  simp [endMarker]

/-! ### Distance and bounded variation -/

-- The words `1 2` and `1 3` have the longest common prefix `1`, so their distance is `2`.
example : wordDistance [1, 2] [1, 3] = 2 := by
  decide

-- A word is at distance `0` from itself.
example (u : List ℕ) : wordDistance u u = 0 := by
  simp [wordDistance, Cslib.Algorithms.Lean.RadixTrie.commonPrefix_self]
  omega

-- The identity has bounded variation.
example : HasBoundedVariation fun w : List ℕ ↦ some w := by
  intro k
  refine ⟨k, fun u v x y hu hv hd ↦ ?_⟩
  cases hu
  cases hv
  exact hd

end Cslib.Automata
