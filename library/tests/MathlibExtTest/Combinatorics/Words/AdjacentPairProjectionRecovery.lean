/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.AdjacentPairProjectionRecovery
public meta import MathlibExt.Combinatorics.Words.AdjacentPairProjectionRecovery

open LetterViews
#guard view 0 1 [0,2,1,0,2] == [0,1,0]
#guard view 0 1 [2,0,1] == view 0 1 [0,2,1]
example : Covered (fun a b : Nat => a+b=1) [0,1,0] := by simp [Covered]
