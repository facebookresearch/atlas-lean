/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ConcatenationActiveCutCounter
public meta import CSLibExt.Computability.Automata.ConcatenationActiveCutCounter

open CutCounter
private def allBits : DFA Bool Unit := ⟨fun _ _ => (),(),Set.univ⟩
private instance : DecidablePred (· ∈ allBits.accept) := fun _ => isTrue trivial
#guard (([true,false].foldl (advance allBits allBits) ((),[()])).2).length == 3
#guard (cuts ([] : List Bool)).length == 1
