/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DfaShuffleSwapBoundary
public meta import CSLibExt.Computability.Automata.DfaShuffleSwapBoundary

open ShuffleEdge
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
#guard List.partitionMap id [Sum.inr false,Sum.inl true] == ([true],[false])
example : m.eval [false,true]≠m.eval [true,false] := by decide
private instance : DecidablePred (· ∈ m.accept) := fun q => inferInstanceAs (Decidable (q=true))
example : (Finset.univ.filter (fun z : Bool × Unit => z.1)).card=1 := by decide
example : m.eval [false,true,false]=m.eval [true,false,false] := rfl
