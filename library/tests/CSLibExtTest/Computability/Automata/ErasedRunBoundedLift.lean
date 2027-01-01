/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ErasedRunBoundedLift
public meta import CSLibExt.Computability.Automata.ErasedRunBoundedLift

open ErasedLift Script
private def machine : DFA (Unit ⊕ Bool) Bool := ⟨fun q a => a.elim (fun _ => !q) id,false,{true}⟩
private def script := next [(),(),()] false (stop [(),()])
#guard observe machine script false == ([(false,true,false)],false)
#guard observe machine (next [()] false (stop [])) false == observe machine script false
example : Short 2 (next [()] false (stop [])) := by simp [Short]
#guard observe machine (stop [(),(),()]) false == ([],true)
