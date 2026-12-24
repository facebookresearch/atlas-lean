/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.UnaryPrintClock
public meta import CSLibExt.Computability.UnaryPrintClock

open UnaryPrinter

#guard (tick (state 0)).2 == some []
#guard (tick (state 1)).2 == none
#guard (tick (state 2)).2 == some [false]
#guard (tick (state 4)).2 == none
#guard (tick (state 5)).2 == some [false,false]
#guard state 6 == (3,[])
#guard (tick (state 9)).2 == some [false,false,false]
example (t : Nat) : (tick (state t)).2 ≠ some [true] := by
  intro h; have := ((emits_iff _ _).1 h).1; contradiction
