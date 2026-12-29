/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RotatedDistrictSeatLoss
import Mathlib.Tactic

open MathlibExt.GameTheory.RotatedDistrictSeatLoss

example : seats 2 3 (fun i => 2 - i % 3)
    (fun i => if i % 3<2 then 1 + i % 3 else 0) true=0 := by decide
