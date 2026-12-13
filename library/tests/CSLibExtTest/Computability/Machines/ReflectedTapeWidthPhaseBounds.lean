/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ReflectedTapeWidthPhaseBounds
public meta import CSLibExt.Computability.Machines.ReflectedTapeWidthPhaseBounds

import Mathlib.Tactic
open WallPhase
example : fits {(0,0),(2,2),(3,1)} 2 0 := by norm_num [fits]
example : ¬fits {(0,0),(2,2),(3,1)} 3 0 := by norm_num [fits]
