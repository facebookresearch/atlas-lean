/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem433
import Mathlib.Tactic.NormNum

/-!
# Fixed generator counts in Erdős problem 433
-/

open Filter MathlibExt.NumberTheory.ErdosProblem433Wanted

example : Tendsto (fun n : ℕ => (maxFrobenius 2 n : ℝ) / (n : ℝ) ^ 2) atTop (nhds 1) := by
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  simpa [h] using erdos433_holds 2 (by decide)

example : Tendsto (fun n : ℕ => (maxFrobenius 4 n : ℝ) / ((n : ℝ) ^ 2 / 3)) atTop (nhds 1) := by
  have h : (4 : ℝ) - 1 = 3 := by norm_num
  simpa [h] using erdos433_holds 4 (by decide)
