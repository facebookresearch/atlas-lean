/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.GreedyCanalizingDecisionListPeeling
public meta import CSLibExt.Complexity.BooleanFunctions.GreedyCanalizingDecisionListPeeling

open CanalList
private def table := eval false [(false,true,true),(true,false,true)]
#guard table id == false
#guard table Bool.not == true
example : ∀ x,slice table false true x=true := by intro x; simp [table,slice,eval]
