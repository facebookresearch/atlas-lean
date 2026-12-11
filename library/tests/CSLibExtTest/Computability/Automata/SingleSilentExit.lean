/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SingleSilentExit
public meta import CSLibExt.Computability.Automata.SingleSilentExit

open SingleExit
private def m : DFA Bool Bool := ⟨fun s x => xor s x,false,{false}⟩
example : (machine m).IsPath (some false) none [none] :=
  ((characterization m).2 _ _).2 ⟨[],rfl,rfl⟩
example : [true,true] ∈ (machine m).accepts := by rw [(characterization m).1]; rfl
example : [true] ∉ (machine m).accepts := by rw [(characterization m).1]; change ¬true = false; decide
example : ¬(machine m).IsPath (some false) none [] := by simp
