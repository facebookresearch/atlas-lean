/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CyclicCopySweepMinimumTicks
public meta import CSLibExt.Computability.Machines.CyclicCopySweepMinimumTicks

open CopyRun
#guard (List.range 4).map (early (fun _ => 3)) == [0,1,2,3]
#guard early (fun i => if i=0 then 3 else i-1) 3 == 0
