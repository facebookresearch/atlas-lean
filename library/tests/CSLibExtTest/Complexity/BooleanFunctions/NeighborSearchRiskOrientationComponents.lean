/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.NeighborSearchRiskOrientationComponents
public meta import CSLibExt.Complexity.BooleanFunctions.NeighborSearchRiskOrientationComponents

import Mathlib.Tactic
open SearchRatio
example : menu 4 2 (true,true)=menu 4 2 (false,false) := by norm_num [menu]
example : menu 5 2 (true,true)=menu 5 2 (false,true) ∧
    menu 5 2 (true,true)≠menu 5 2 (true,false) := by
  norm_num [menu]
