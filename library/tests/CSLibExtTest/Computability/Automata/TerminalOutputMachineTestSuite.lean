/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TerminalOutputMachineTestSuite
public meta import CSLibExt.Computability.Automata.TerminalOutputMachineTestSuite

open FlushTest Cslib.Automata
private def late : SequentialTransducer Unit Bool Bool :=
  ⟨fun _ _ => ((),[true]),(),Set.univ,[],fun _ => [true]⟩
private def early : SequentialTransducer Unit Bool Bool :=
  ⟨fun _ _ => ((),[true]),(),Set.univ,[true],fun _ => []⟩
#guard result late [false,true] == result early [false,true]
#guard (suite ({[]} : Finset (List Bool))).card == 3
example : ∀ w y,late.Translates w y ↔ early.Translates w y := by
  apply (equivalence late early (by simp [late]) (by simp [early]) {[]} ?_).2
  · constructor <;> decide
  · intro w; exact ⟨[],by simp,Subsingleton.elim ..,Subsingleton.elim ..⟩
