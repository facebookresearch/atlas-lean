/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PeriodicDfaBlockTollDrift
public meta import CSLibExt.Computability.Automata.PeriodicDfaBlockTollDrift

open BlockDrift
private def m : DFA Bool Bool := ⟨fun q _ => !q,false,{true}⟩
private def fee (q _ : Bool) : Int := if q then 1 else -3
#guard toll m fee false (blocks [true] 5) == -7
#guard toll m fee true (blocks [] 9) == 0
example (c : Nat) : toll m fee false (blocks [true] (2+c*2+1))=
    -2+(c:Int)*(-2)+(-3) := (drift m fee [true] false c 1).2
