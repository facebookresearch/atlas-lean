/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ZeroFramedBranchWords
public meta import CSLibExt.Computability.Languages.ZeroFramedBranchWords

open FramedBranches
#guard parse 0 []
#guard parse 1 [false,true,false]
#guard !parse 0 [false,true,false]
#guard !parse 3 [true,false,false]
#guard parse 3 [false,false,true,false,true,false]
example : ¬Generates [true,false,false] := by intro h; cases h
