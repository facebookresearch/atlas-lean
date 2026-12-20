/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.OffsetTickWinner
import Mathlib.Tactic

open MathlibExt.GameTheory.OffsetTickWinner

example : Wins (fun i => if i=0 then 2 else 1) 3 (3 / 2) 1 := by
  norm_num [Wins]
