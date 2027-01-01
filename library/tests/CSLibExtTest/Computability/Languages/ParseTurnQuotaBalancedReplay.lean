/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseTurnQuotaBalancedReplay
public meta import CSLibExt.Computability.Languages.ParseTurnQuotaBalancedReplay

open TurnReplay
#guard give 4 0 0 2 + give 4 0 2 2 == 1 && give 4 2 0 2 + give 4 2 2 2 == 1
private def T := Shape.fork .leaf (.fork .leaf .leaf)
-- In two runs the root reverses once and the right child never does.
#guard profile T 2 (fun a => if a=[] then 1 else 0) 0 == [2,1,3]
