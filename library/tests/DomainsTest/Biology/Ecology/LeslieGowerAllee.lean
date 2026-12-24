/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LeslieGowerAllee
import Mathlib.Tactic.NormNum

/-! # Tests for the Leslie–Gower nullclines and fold -/

open Domains.Biology.Ecology.LeslieGowerAllee

example : foldX 2 (7 / 32) = 1 / 4 := by
  have h : Real.sqrt (2 * (2 - 1 - 7 / 32)) = 5 / 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [foldX, h]
  norm_num

example : preyNullcline 2 (7 / 32) (1 / 4) = 9 / 32 := by
  norm_num [preyNullcline]

example (ε : ℝ) : field 2 (7 / 32) 1 (33 / 32) 1 ε (1 / 4, 9 / 32) = 0 := by
  norm_num [field, Prod.ext_iff]

example : field 2 (7 / 32) 1 2 1 0 (0, 3) = 0 := by
  norm_num [field, Prod.ext_iff]

example : ¬ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ field 3 (1 / 10) (1 / 10) 10 (1 / 100)
    (1 / 1000) (x, y) = 0 :=
  regionOne_counterexample.2 _ (by norm_num)

example : field 3 (1 / 10) (1 / 10) 10 (1 / 100) 0 (1 / 2, 3 / 25) = 0 := by
  norm_num [field, Prod.ext_iff]
