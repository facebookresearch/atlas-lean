/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.GateTraceErrorCoordinates
public meta import MathlibExt.Complexity.GateTraceErrorCoordinates

open GateDefects
private def gs : List (List Bool → Bool) := [fun _ => true,fun h => h.headD false]
#guard errors gs [] [false,false] == some [true,false]
#guard replay gs [] [true,false] == some [false,false]
#guard replay gs [] [true] == none
