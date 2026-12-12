/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PairedRangeMinimumAnswerCensus
public meta import CSLibExt.Complexity.BooleanFunctions.PairedRangeMinimumAnswerCensus

open RangeAnswers
private def a (i : Nat) := [3,1,1,0].getD i 5
#guard lo a 2 == 2
#guard hi a 4 1 == 3
#guard hi a 4 3 == 4
private def b (i : Nat) := [2,0,3,1].getD i 5
example : Wins a 1 (0,4) → False := by decide
example : Wins a 3 (0,4) ∧ Wins b 1 (0,4) := by decide
#guard (min 3 1+1-max (lo a 3) (lo b 1))*(min (hi a 4 3) (hi b 4 1)-max 3 1) == 2
