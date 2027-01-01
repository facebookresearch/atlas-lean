/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeFrontierDiscoveryItinerary
public meta import CSLibExt.Computability.Machines.TapeFrontierDiscoveryItinerary

open TapeRecord
#guard bill 0 [true,true,false,false] 0 0 0 == 8
#guard bill 0 [true,false,true,false] 0 0 0 == 12
#guard log 0 0 0 [true,false,false,true] == ([true,false],0)
