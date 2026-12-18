/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Signals.FirstOrderFilters
import Mathlib.Tactic.NormNum

open MathlibExt.ControlTheory

example : ‖firstOrderLowPass 0‖ ^ 2 = 1 := by
  rw [firstOrderLowPass_sq_norm]
  norm_num

example : ‖firstOrderHighPass 0‖ ^ 2 = 0 := by
  rw [firstOrderHighPass_sq_norm]
  norm_num

example : ‖firstOrderLowPass 2‖ ^ 2 = 1 / 5 := by
  rw [firstOrderLowPass_sq_norm]
  norm_num

example : ‖firstOrderHighPass (-2)‖ ^ 2 = 4 / 5 := by
  rw [firstOrderHighPass_sq_norm]
  norm_num

example : ‖firstOrderLowPass (-1)‖ ^ 2 = 1 / 2 ∧
    ‖firstOrderHighPass (-1)‖ ^ 2 = 1 / 2 := by
  apply (firstOrderFilters_half_power_iff (-1)).2
  norm_num

example : ¬ (‖firstOrderLowPass 2‖ ^ 2 = 1 / 2 ∧
    ‖firstOrderHighPass 2‖ ^ 2 = 1 / 2) := by
  rw [firstOrderFilters_half_power_iff]
  norm_num
