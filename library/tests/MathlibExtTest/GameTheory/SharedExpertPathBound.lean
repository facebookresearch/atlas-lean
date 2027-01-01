/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SharedExpertPathBound
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedExpertPathBound

example : update (fun _ : Bool => 1 / 2) (fun i => if i then 2 else 1) (fun _ _ => 1 / 2) true =
    3 / 4 := by
  norm_num [update]
