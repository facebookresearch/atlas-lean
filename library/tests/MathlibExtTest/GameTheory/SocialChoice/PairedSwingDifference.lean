/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PairedSwingDifference
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedSwingDifference

example : power (fun _ : Unit => 1) (fun _ => 1 / 3) (fun _ => 2) 4 1 4-
    power (fun _ : Unit => 1) (fun _ => 1 / 3) (fun _ => 2) 1 4 4 = 1 := by norm_num [power, win]
