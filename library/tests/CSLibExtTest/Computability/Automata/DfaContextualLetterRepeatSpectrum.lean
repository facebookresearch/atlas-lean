/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaContextualLetterRepeatSpectrum
public meta import CSLibExt.Computability.Automata.DfaContextualLetterRepeatSpectrum

open LetterPeriod
private def toggle : DFA Unit Bool := ⟨fun q _ => !q,false,{true}⟩
example : ¬Safe toggle () 1 := by
  intro h; have e := (h [] []).1 (show true ∈ ({true} : Set Bool) from rfl); contradiction
example : Safe toggle () 0 := by intro u v; simp
