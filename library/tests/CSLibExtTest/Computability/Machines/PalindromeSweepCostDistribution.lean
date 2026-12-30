/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.PalindromeSweepCostDistribution
public meta import CSLibExt.Computability.Machines.PalindromeSweepCostDistribution

open MirrorSweep
#guard sweep [(true,false)] == (false,4)
#guard sweep [(true,true),(false,true)] == (false,13)
#guard sweep [(true,true),(false,false)] == (true,15)
#guard word [(true,true),(false,false)] == [true,false,false,true]
