/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FractionPriorityPeriod
public meta import CSLibExt.Computability.Machines.FractionPriorityPeriod

open FractionDispatch
private def p := [(2,1),(1,2)]
#guard pick p 6 == some (2,1)
#guard pick p 9 == some (1,2)
#guard pick p 5 == none
#guard period p == 6
