/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ImplicitNeighborSlot
public meta import CSLibExt.Computability.Complexity.ImplicitNeighborSlot

open NeighborSlot
#guard scan 0 0 [false,true,false,true] == (2,2)
#guard scan 0 1 [false,true,false,true] == (4,4)
#guard scan 0 2 [false,true,false,true] == (0,4)
#guard scan 0 0 [] == (0,0)
example := field [true,false,true] 1 1
