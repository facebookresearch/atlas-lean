/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FirstRightBoundaryCutoff
public meta import CSLibExt.Computability.Machines.FirstRightBoundaryCutoff

open RightDeparture
private def boundaryFlip : Bool × Bool → Option (Bool × Bool × Bool) := fun (q,a) => some (q,!a,a)
#guard !(scan boundaryFlip 1 (false,false))
#guard scan boundaryFlip 2 (false,false)
#guard !(scan (fun _ : Bool × Bool => none) 10 (true,true))
