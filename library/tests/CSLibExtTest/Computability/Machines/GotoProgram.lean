/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.GotoProgram
import CSLibExt.Foundations.Relation.RunSteps

/-!
# Tests for GOTO programs
-/

namespace Cslib.GotoProgram

open StepFunction

-- With no instructions the initial location is already terminal.
example (p : GotoProgram 0 0) (a : ℕ) : p.step (.initial a) = none := by
  rw [step_eq_none_iff]
  rfl

-- Even the single register may be compared with itself, yielding a loop at location zero.
example (a : ℕ) :
    (⟨fun _ => .jumpEq 0 0 0⟩ : GotoProgram 1 0).step (.initial a) = some (.initial a) := by
  simp [step, State.initial, Instr.exec, Fin.snoc]

-- Increment the second register, then skip the reset of the first if they agree.
private def sample : GotoProgram 3 1 where
  code j := match j.val with
    | 0 => .inc 1
    | 1 => .jumpEq 0 1 3
    | _ => .reset 0

private def observe (s : State 3 1) := (s.pc, s.regs 0, s.regs 1)

example (a : ℕ) : observe (.initial a) = (0, a, 0) := rfl

example (a : ℕ) : (sample.step (.initial a)).map observe = some (1, a, 1) := rfl

example : (runSteps sample.step 2 (.initial 1)).map observe = some (3, 1, 1) := rfl

example : runSteps sample.step 3 (.initial 1) = none := rfl

example : (runSteps sample.step 2 (.initial 5)).map observe = some (2, 5, 1) := rfl

example : (runSteps sample.step 3 (.initial 5)).map observe = some (3, 0, 1) := rfl

end Cslib.GotoProgram
