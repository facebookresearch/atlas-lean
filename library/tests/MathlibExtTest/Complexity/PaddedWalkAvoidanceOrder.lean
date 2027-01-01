/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PaddedWalkAvoidanceOrder
public meta import MathlibExt.Complexity.PaddedWalkAvoidanceOrder

open WalkPadding
private def edges (q : Bool) := [!q]
#guard miss edges id 1 false == 0
#guard miss (hold edges (fun _ => 1)) id 2 false == 1/4
#guard miss (hold edges (fun _ => 1)) id 0 true == 0
