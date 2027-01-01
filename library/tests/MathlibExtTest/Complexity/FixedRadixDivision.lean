/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FixedRadixDivision
public meta import MathlibExt.Complexity.FixedRadixDivision

open RadixDivision
#guard pass 10 2 0 [1,2,3] == ([0,6,1],1)
#guard digits 10 2 8 [1,2,3] == some [1,1,0,1,1,1,1]
#guard digits 2 10 6 [1,0,1,1,0] == some [2,2]
#guard digits 7 3 1 [] == some [0]
#guard digits 10 2 1 [9] == none
