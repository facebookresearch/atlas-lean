/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.ReflectedAssignmentCoordinateFlips
public meta import CSLibExt.Computability.Machines.ReflectedAssignmentCoordinateFlips

open ReflectedScan
#guard rows 2 false == [[false,false],[false,true],[true,true],[true,false]]
#guard scan false ((rows 4 false).map (fun w => w[3]?.getD false)) == (false,8)
#guard scan true [] == (true,0)
