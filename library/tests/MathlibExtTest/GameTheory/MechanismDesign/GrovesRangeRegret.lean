/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GrovesRangeRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.GrovesRangeRegret

example : utility (fun a : Bool => if a then 4 else 0) (fun _ => 1)
    id 7 (fun _ => 2) true = -4 := by
  norm_num [utility]
