/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.PrioritizedStreamingStringTransducer

/-! # Tests for prioritized streaming string transducers -/

namespace Cslib.Automata.PSST

-- A nonempty prefix is captured; an ε-move switches to a suffix that is not captured.
-- This is the prefix/suffix structure of Chen et al., Example 4.3, over a binary alphabet.
private def prefixCapture (lazy : Bool) : Machine (Fin 3) Bool Unit where
  statesFinite := inferInstance
  alphabetFinite := inferInstance
  registersFinite := inferInstance
  initial := 0
  letter q _ := if q = 0 then [1] else [q]
  high q := if lazy && q == 1 then [2] else []
  low q := if !lazy && q == 1 then [2] else []
  letterNodup := by intro q a; split <;> simp
  epsilonNodup := by
    intro q
    cases lazy <;> by_cases h : q = 1 <;> simp [h]
  update _ a p _ :=
    match a with
    | none => [.inl ()]
    | some c => if p = 1 then [.inl (), .inr c] else [.inl ()]
  output q := if q = 2 then some [.inl ()] else none

example : (prefixCapture false).eval [false, true, false] = some [false, true, false] :=
  by decide +kernel

example : (prefixCapture true).eval [false, true, false] = some [false] := by decide +kernel

example : (prefixCapture false).eval [] = none := by decide +kernel

-- The top-priority edge is legal, but it leads to a dead end rather than an accepted output.
private def fallback : Machine (Fin 3) Bool Unit where
  statesFinite := inferInstance
  alphabetFinite := inferInstance
  registersFinite := inferInstance
  initial := 0
  letter q a := if q = 0 ∧ a = false then [1] else []
  high q := if q = 0 then [2] else []
  low _ := []
  letterNodup := by intro q a; split <;> simp
  epsilonNodup := by intro q; by_cases h : q = 0 <;> simp [h]
  update _ _ _ _ := []
  output q := if q = 1 then some [.inr true] else none

example : fallback.eval [false] = some [true] := by decide +kernel

example : fallback.eval [false, true] = none := by decide +kernel

-- Both letter targets accept. The public relation must expose only the earlier target's output.
private def orderedLetters : Machine (Fin 3) Bool Unit where
  statesFinite := inferInstance
  alphabetFinite := inferInstance
  registersFinite := inferInstance
  initial := 0
  letter q a := if q = 0 ∧ a = false then [1, 2] else []
  high _ := []
  low _ := []
  letterNodup := by
    intro q a
    split
    · decide
    · simp
  epsilonNodup := by intros; simp
  update _ _ _ _ := []
  output q := if q = 0 then none else some [.inr (q == 2)]

example : (orderedLetters.runs [false]).length = 2 := by decide +kernel

example : Cslib.Automata.Transducer.Translates orderedLetters [false] [false] := by
  show (orderedLetters.eval [false] = some [false])
  decide +kernel

example : ¬ Cslib.Automata.Transducer.Translates orderedLetters [false] [true] := by
  show ¬ (orderedLetters.eval [false] = some [true])
  decide +kernel

-- After taking the ε-loop, it is disabled only until a letter is consumed. With no input
-- left, taking it once more beats the proper accepting prefix that would stop immediately.
private def epsilonLoop : Machine Unit Bool Unit where
  statesFinite := inferInstance
  alphabetFinite := inferInstance
  registersFinite := inferInstance
  initial := ()
  letter _ _ := [()]
  high _ := [()]
  low _ := []
  letterNodup := by intros; simp
  epsilonNodup := by intros; simp
  update _ a _ _ := [.inl (), .inr (a.getD true)]
  output _ := some [.inl ()]

example : epsilonLoop.eval [false, false] = some [true, false, true, false, true] :=
  by decide +kernel

example : epsilonLoop.eval [] = some [true] := by decide +kernel

example : (epsilonLoop.runs []).length = 2 := by decide +kernel

-- A letter sets both registers to distinct values; the next letter swaps their old values.
private def simultaneous : Machine Unit Bool Bool where
  statesFinite := inferInstance
  alphabetFinite := inferInstance
  registersFinite := inferInstance
  initial := ()
  letter _ _ := [()]
  high _ := []
  low _ := []
  letterNodup := by intros; simp
  epsilonNodup := by intros; simp
  update _ a _ x := if a == some true then [.inl (!x)] else [.inr x]
  output _ := some [.inl false, .inl true]

example : simultaneous.eval [false, true] = some [true, false] := by decide +kernel

example : simultaneous.Copyless := by
  intro q a p _ x
  cases q
  cases p
  cases a with
  | none => cases x <;> decide +kernel
  | some b => cases b <;> cases x <;> decide +kernel

private def copyful : Machine Unit Bool Bool :=
  { simultaneous with update := fun _ _ _ _ => [.inl true] }

example : ¬ copyful.Copyless := by
  intro h
  have h' : 2 ≤ 1 := h () (some false) () (by decide +kernel) true
  exact (by decide : ¬ 2 ≤ 1) h'

end Cslib.Automata.PSST
