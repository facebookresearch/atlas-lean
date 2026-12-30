/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.TentInversion
import Mathlib.Tactic.NormNum

open MetaMathlibExt.Tent Complex MeasureTheory
open scoped Real

example : kernel 2 0 = 2 := by simpa using kernel_zero (a := 2) (by norm_num)

example (d : ℝ) : (∫ t : ℝ, weight 1 (-1) (d + t * I)) = 0 := by
  rw [integral_weight (by norm_num)]
  norm_num [tent]

example : (∫ t : ℝ, weight 1 0 (t * I)) = 2 * π := by
  simpa using integral_weight (a := 1) (by norm_num) 0 0
