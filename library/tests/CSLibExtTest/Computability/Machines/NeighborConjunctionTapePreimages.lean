/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.NeighborConjunctionTapePreimages
public meta import CSLibExt.Computability.Machines.NeighborConjunctionTapePreimages

open NeighborBits
#guard ways [true,false,true] true == 0
#guard ways [false,false] false == 3
#guard ways [true,true] true == 1
