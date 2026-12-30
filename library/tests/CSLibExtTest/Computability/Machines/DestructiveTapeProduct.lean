/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.DestructiveTapeProduct
public meta import CSLibExt.Computability.Machines.DestructiveTapeProduct

open TapeProduct
#guard run 2 [true,true] [false,true] [] == some ([],[],[false,true,true])
#guard run 1 [true,true] [false,true] [] == none
#guard run 0 [true] [false,false] [] == some ([],[],[false])
#guard run 3 [] [true,true] [true,false] == some ([],[],[true])
