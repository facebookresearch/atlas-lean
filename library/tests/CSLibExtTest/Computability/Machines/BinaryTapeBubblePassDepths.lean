/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.BinaryTapeBubblePassDepths
public meta import CSLibExt.Computability.Machines.BinaryTapeBubblePassDepths

open BubbleTape
#guard pass [true,true,false,false] == ([true,false,false,true],2)
#guard depths [true,false,false,true] == [1,1]
#guard pass [true,false,false,true] == ([false,false,true,true],2)
