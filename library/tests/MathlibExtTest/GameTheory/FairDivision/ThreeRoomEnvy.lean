/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ThreeRoomEnvy
import Mathlib.Tactic

open MathlibExt.GameTheory.ThreeRoomEnvy

-- No length-two cycle obstructs this pattern, but one three-cycle forces tolerance one.
example : ¬ ∃ x y z, x + y + z=0 ∧ Supports 1 (-1) (-1) 1 1 (-1) (1 / 2) x y z := by
  rw [cycles]; norm_num
example : ∃ x y z, x + y + z=10 ∧ Supports 1 (-1) (-1) 1 1 (-1) 1 x y z := by rw [cycles]; norm_num
