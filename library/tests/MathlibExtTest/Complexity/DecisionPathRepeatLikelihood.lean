/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DecisionPathRepeatLikelihood
public meta import MathlibExt.Complexity.DecisionPathRepeatLikelihood

open PathLaw Tree
private def t : Tree Bool Nat := ask false (ask false (stop 1) (stop 2)) (stop 0)
#guard inspect t [false,true] == some (2,{false},{false})
#guard inspect t [false] == none
#guard run (fun _ => false) t == ([false,false],1)
