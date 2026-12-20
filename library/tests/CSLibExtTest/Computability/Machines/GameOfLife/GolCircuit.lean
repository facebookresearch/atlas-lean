/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.Circuit

open Cslib.Computability.GameOfLife

-- Matched communication can be internalized for an unbounded arbitrary stream run.
example {c : Modifiers} {s port : State} (h : Run c s)
    (hc : ∀ n, (c n).CanAssert port) :
    Run (fun n => (c n).assertPort port) s := h.assertPort hc

-- A closed physical circuit retains output assertions along ordinary Life evolution.
example {area : Set Point} {ports : Ports} {s : State}
    (h : CircuitRun area ports ports s) (k : ℕ) :
    ioSteps k (fun n => (circuitModifiers area ports ports n).clear) 0 s (step^[k] s) :=
  h.closed k

#print axioms ioStep_assertPort
#print axioms ioSteps_assertPort
#print axioms Run.assertPort
#print axioms circuitModifiers_canClear
#print axioms CircuitRun.closed


-- Evaluate the hand-entered spaceship geometry in every direction.
example (d : Direction) : (lwssLocal d).card = 9 := by
  cases d <;> decide

example : Direction.north.offset = ![0, -1] := rfl
example : Direction.east.offset = ![1, 0] := rfl

-- Empty port families have no exchange at either phase boundary.
example : activePorts ∅ 29 = ∅ := by ext p; simp [activePorts, phasePorts]
example : activePorts ∅ 59 = ∅ := by ext p; simp [activePorts, phasePorts]
