/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.ShiftSweep
meta import CSLibExt.Computability.ShiftSweep

/-! # A single physical sweep applies different shifts to three logical tracks -/
open Cslib.Computability.ShiftSweep
private def col (a b c : Nat) : Column 3 Nat := fun i => if i = 0 then a else if i = 1 then b else c
private def w : Window 3 Nat := ([col 2 12 22,col 3 13 23],col 1 11 21,[col 4 14 24])
private def dir (i : Fin 3) : Option Bool := if i = 0 then some false else if i = 1 then some true else none
private def result := shift 0 w (col 8 18 28) dir
#guard result.2 == 6
#guard result.1.2.1 0 == 2 && result.1.2.1 1 == 14 && result.1.2.1 2 == 28
#guard sides 0 result.1 true 0 0 == 8 && sides 0 result.1 true 1 0 == 4
#guard sides 0 result.1 false 0 1 == 18 && sides 0 result.1 false 2 1 == 13
#guard sides 0 result.1 false 0 0 == 3 && sides 0 result.1 false 1 0 == 0
#guard sides 0 result.1 false 0 2 == 22 && sides 0 result.1 true 2 2 == 0
private def table (q : Nat) (p : Column 3 Nat) :=
  if q = 2 then none else some (q+1,(fun i => p i+1),dir)
#guard (simulate 0 table 9 0 w).1 == 2
#guard (simulate 0 table 9 0 w).2.2 == 14
#guard (simulate 0 table 0 0 w).2.2 == 0
