/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MarkedDeletionSweep
public meta import CSLibExt.Computability.Machines.MarkedDeletionSweep

open DeletionSweep
#guard tick (.inspect [1] [2,3]) == .carry [1] 2 [3]
#guard head (tick (.inspect [1] [2,3])) == 1
#guard (List.range 11).foldl (fun s _ => tick s) (.mark 7 [8,9]) == .stop [8,9]
#guard (List.range 3).foldl (fun s _ => tick s) (.mark 7 []) == .stop []
