/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.EndStateTuringMachine

/-! # Examples of Turing machines with a start state and an end state -/

namespace Cslib.Computability.EndStateTuringMachineTest

open CSLibExt.Computability.OneTapeMachine (Move)

/-- A machine over the bits with states `0` (start) and `1` (end): from the start state it writes
`true` and moves right into the end state, which keeps every symbol and keeps the head. -/
private def writeOne : EndStateTuringMachine Bool (Fin 2) where
  blank := false
  start := 0
  final := 1
  transition p := if p.2 = 0 then (true, 1, .right) else (p.1, 1, .stay)

-- On the blank tape the start state writes `true`, enters the end state and moves right.
example : writeOne.transition (writeOne.blank, writeOne.start) = (true, writeOne.final, .right) :=
  rfl

-- The end state is not a halting state: the machine takes a step there too, and stays in it.
example (a : Bool) : (writeOne.transition (a, writeOne.final)).2.1 = writeOne.final := rfl

example : writeOne.start ≠ writeOne.final := by decide

-- The start state and the end state may coincide.
example : EndStateTuringMachine Unit Unit :=
  ⟨(), (), (), fun _ => ((), (), .left)⟩

end Cslib.Computability.EndStateTuringMachineTest
