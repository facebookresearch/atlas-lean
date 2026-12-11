/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.BranchSumTrace
public meta import CSLibExt.Algorithms.Lean.DynamicProgramming.BranchSumTrace

open BranchSum
#guard leaves [0,2,2] 0 == [0,2,2,4,0,2,2,4]
#guard ways [0,2,2] 2 == 4
#guard ways [0,0,0] 0 == 8
#guard ways [4,7] 3 == 0
#guard replay [2,3] 8 [true,false] == some 10
#guard replay [2,3] 8 [true] == none
example (xs : List Nat) : (leaves xs 0).length = 2^xs.length := (multiplicity xs 0).2.2
