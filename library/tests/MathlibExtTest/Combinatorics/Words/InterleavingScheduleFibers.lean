/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.InterleavingScheduleFibers
public meta import MathlibExt.Combinatorics.Words.InterleavingScheduleFibers

open ShuffleFibers
#guard ways [0,1] [0] [0,0,1] == 2
#guard ways [0,1] [0] [0,1,0] == 1
#guard ways [0,1] [0] [1,0,0] == 0
#guard ways ([] : List Nat) [] [] == 1
