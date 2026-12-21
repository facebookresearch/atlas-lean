/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.SignedShuffleScheduleImbalance
public meta import MathlibExt.Combinatorics.Words.SignedShuffleScheduleImbalance

open ShuffleSign
#guard ((schedules 2 2).map (fun s => (-1:Int)^crossings s)).sum == 2
#guard ((schedules 3 1).map (fun s => (-1:Int)^crossings s)).sum == 0
