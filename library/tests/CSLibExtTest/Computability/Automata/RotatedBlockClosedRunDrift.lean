/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.RotatedBlockClosedRunDrift
public meta import CSLibExt.Computability.Automata.PeriodicDfaBlockTollDrift
public meta import CSLibExt.Computability.Automata.RotatedBlockClosedRunDrift

open BlockDrift
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
#guard m.evalFrom true (blocks [false,true] 2)
#guard !(m.evalFrom false (blocks [true,false] 2))
#guard toll m (fun q a => if q && !a then -2 else 1) true [false,true] == -1
example : toll m (fun q a => if q && !a then -2 else 1) true [false,true]=
    toll m (fun q a => if q && !a then -2 else 1) false [true,false] := by decide
-- The states closed under two copies of a block biject with those of its cyclic shift.
example : Nonempty ({q : Bool // m.evalFrom q (blocks ([false]++[true]) 2)=q} ≃
    {q : Bool // m.evalFrom q (blocks ([true]++[false]) 2)=q}) := by
  obtain ⟨e,_⟩ := ClosedRotate.conjugacy m (fun _ _ => 0) [false] [true] 1; exact ⟨e⟩
