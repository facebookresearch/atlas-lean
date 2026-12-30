/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SynchronousRunWitness
public meta import CSLibExt.Computability.Automata.SynchronousRunWitness

open RunWitness
private def m : NFA Bool Bool := ⟨fun q a => {u | u = (a || q)}, {false}, {true}⟩
private instance (q a : Bool) : DecidablePred (· ∈ m.step q a) := fun u =>
  inferInstanceAs (Decidable (u = (a || q)))
#guard (verifier m false).eval [(true,true)] == some true
#guard (verifier m false).eval [(false,true),(true,true)] == none
#guard (verifier m false).eval [] == some false
example (w : List Bool) := projection m false rfl w
