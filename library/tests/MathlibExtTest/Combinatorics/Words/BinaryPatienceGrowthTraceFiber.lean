/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryPatienceGrowthTraceFiber
public meta import MathlibExt.Combinatorics.Words.BinaryPatienceGrowthTraceFiber

open PatienceTrace
#guard record [false,true,false] == ([false,true,true],2)
#guard record [false,true,true] == ([false,true,true],1)
