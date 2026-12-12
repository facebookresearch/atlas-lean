/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CyclicClockHalfStepPairings
public meta import CSLibExt.Computability.Automata.CyclicClockHalfStepPairings

open HalfClock
example (s : Bool × ZMod 4) :
    let f := table Bool.not (fun b => if b then (1 : ZMod 4) else 0)
    f (f s)=tick s := by
  obtain ⟨b,z⟩ := s; cases b <;> simp [table,tick]
