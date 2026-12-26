/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.WeightedDfaRetentionTies
public meta import CSLibExt.Computability.Automata.WeightedDfaRetentionTies

open RetainedScore
private def m : DFA Bool Bool := ⟨fun q b => xor q b,false,{true}⟩
private instance : DecidablePred (· ∈ m.accept) := fun q => inferInstanceAs (Decidable (q=true))
#guard optimum m [(true,3),(true,3),(false,0)] false == some (3,4)
#guard optimum m [(false,4)] false == none
