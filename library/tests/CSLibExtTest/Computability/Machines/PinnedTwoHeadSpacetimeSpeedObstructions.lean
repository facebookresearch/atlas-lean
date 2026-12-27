/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.PinnedTwoHeadSpacetimeSpeedObstructions
public meta import CSLibExt.Computability.Machines.PinnedTwoHeadSpacetimeSpeedObstructions

import Mathlib.Tactic
open HeadSpeed

example : ¬fits (fun i : ℤ => i) (fun i => if i%2=0 then 0 else 2) 1 0 1 := by
  norm_num [fits]
example : fits (fun i : ℤ => i) (fun i => if i%2=0 then 0 else 2) 1 0 3 := by
  norm_num [fits]
