/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.DepthCapRevisitMultiplicity
public meta import CSLibExt.Computability.Machines.DepthCapRevisitMultiplicity

open DepthVisits
private def children (i : Nat) := if i=0 then [1,1] else []
#guard pass children 2 0 == [0,1,1]
#guard ((List.range 3).flatMap (fun n => pass children n 0)).count 1 == 4
