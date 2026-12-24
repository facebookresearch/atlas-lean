/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RandomizedCommonProxy
import Mathlib.Tactic

open MathlibExt.GameTheory.RandomizedCommonProxy

example : loss 0=(0, 1 / 4) ∧ loss 1=(1 / 4, 0) := by norm_num [loss]

-- The integral form of the low-class regret at bid one.
example : ∫ z in (0 : ℝ)..1, z * (3 * (1 - z) ^ 2) = 1 / 4 := by
  rw [← (loss_eq_integrals 1).1]; norm_num [loss]
