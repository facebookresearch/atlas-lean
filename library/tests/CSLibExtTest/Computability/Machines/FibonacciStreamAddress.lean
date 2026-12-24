/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FibonacciStreamAddress
public meta import CSLibExt.Computability.Machines.FibonacciStreamAddress

open FibStream
#guard locate 8 0 6 == some (3,2)
#guard bit 3 2 == some true
#guard bit 2 2 == none
#guard (blocks 4).1 == [false,true,true,false,true]
