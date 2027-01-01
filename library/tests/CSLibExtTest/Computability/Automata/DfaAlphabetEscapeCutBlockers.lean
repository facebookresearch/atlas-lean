/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaAlphabetEscapeCutBlockers
public meta import CSLibExt.Computability.Automata.DfaAlphabetEscapeCutBlockers

open LetterBarrier
private def M : DFA Bool Bool := ⟨(· || ·),false,{true}⟩
#guard escape M {false} == {true}
#guard escape M {false,true} == ∅
example : Blocks M {true} := by
  apply ((cuts M {true}).1).2; refine ⟨{false},⟨by decide,?_⟩,?_⟩
  · intro p pm; rw [Finset.mem_singleton] at pm; subst p; change false ∉ ({true} : Set Bool); decide
  · decide
