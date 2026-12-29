/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.FixedShapeTerminalRepair
public meta import CSLibExt.Computability.Languages.FixedShapeTerminalRepair

open ShapeRepair
private def term (q : Bool) := if q then [false,true] else [false]
private def bin (q : Bool) : List (Bool × Bool) := if q then [(false,true)] else []
#guard cost term bin (.fork (.leaf true) (.leaf true)) true == some 1
#guard cost term bin (.fork (.leaf false) (.leaf true)) true == some 0
#guard cost term bin (.fork (.leaf false) (.leaf true)) false == none
