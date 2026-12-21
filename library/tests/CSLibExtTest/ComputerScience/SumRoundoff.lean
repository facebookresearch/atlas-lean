/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SumRoundoff
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tests for roundoff at precision one
-/

open Cslib.Algorithms.Lean.FloatingPoint

-- Both 4 + 1 and 4 - 1 are inexact at one bit. The latter is a tie.
example :
    |fl 1 (5 : ℝ) - 5| ≤ 1 ∧ IsFloat 1 (fl 1 (5 : ℝ) - 5) ∧
    |fl 1 (3 : ℝ) - 3| ≤ 1 ∧ IsFloat 1 (fl 1 (3 : ℝ) - 3) := by
  have ha : IsFloat 1 (4 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : IsFloat 1 (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num⟩
  obtain ⟨hs, hd⟩ := abs_nearest_roundoff_le_min_and_isFloat 1 le_rfl 4 1 ha hb
  have hs' := hs _ (isFloat_fl le_rfl _) (fun _ hf => abs_fl_sub_le_of_isFloat le_rfl _ hf)
  have hd' := hd _ (isFloat_fl le_rfl _) (fun _ hf => abs_fl_sub_le_of_isFloat le_rfl _ hf)
  norm_num at hs' hd'
  exact ⟨hs'.1, hs'.2, hd'⟩
