/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CommutingClockRetractionLoadCensus
public meta import CSLibExt.Computability.Automata.CommutingClockRetractionLoadCensus

import Mathlib.Tactic
open ClockRetraction
private def tick (x : Fin 4) : Fin 4 := ![1,0,3,2] x
private def cycle (x : Fin 4) := x.val/2
private def offset (x : Fin 4) := x.val%2
private def originImage (_ : ℕ) : Fin 4 := 0
example : ∀ i, table tick cycle offset originImage i=![0,1,0,1] i := by decide
example : ∀ i, tick (table tick cycle offset originImage i)=
    table tick cycle offset originImage (tick i) := by
  decide
private def alternate (c : ℕ) : Fin 4 := if c=0 then 0 else 1
example : table tick cycle offset alternate 2 ≠ table tick cycle offset originImage 2 := by decide
example : ∀ i, table tick cycle offset alternate (table tick cycle offset alternate i)=
    table tick cycle offset alternate i := by decide
