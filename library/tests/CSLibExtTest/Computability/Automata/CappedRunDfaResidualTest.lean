/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.CappedRunDfaResidualTest
public meta import CSLibExt.Computability.Automata.CappedRunDfaResidualTest

open RunCap
#guard clip 2 [(true,4),(false,0),(true,1)] == [true,true,true]
#guard (clip 0 [(false,6)]).isEmpty
private def toggle : DFA Bool Bool := ⟨fun q a => xor q a,false,{true}⟩
example : spell [(true,2)] ∉ toggle.accepts ∧ clip 1 [(true,2)] ∈ toggle.accepts := by
  change false ≠ true ∧ true = true
  decide
