/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.ZipTransporter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests of the ZIP equilibrium equations with positive and zero zinc input. -/

open Domains.Biology.Dynamics.ZipTransporter

-- With half-saturated influx the third component is strictly between 1/3 and 1.
example : field 4 1 2 6 1 1 ![1 / 2, 1 / 4, 1 / 2, 1 / 2] = 0 := by
  rw [field_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num [quartic]

-- Moving the inhibitor alone changes both of the last two rates.
example : field 4 1 2 6 1 1 ![1 / 2, 1 / 4, 1 / 2, 0] = ![0, 0, 1 / 2, 3 / 2] := by
  funext i
  fin_cases i <;> norm_num [field]

-- The fitted equilibrium at zero external zinc does not belong to the open cube.
example : field 20 13 380 1000 1672 0 ![20 / 21, 0, 1, 0] = 0 := by
  rw [field_zero_zinc_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num
