/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AdaptiveSelectionInformation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open InformationTheory Finset Real

-- An index always picks the matching bit; each individual centered score is a fair sign.
example := adaptive_selection_information
  (fun x j : Bool => if x = j then (1 : ℝ) / 2 else 0)
  (by intro x j; split <;> norm_num) (by norm_num)
  (fun x j => if x = j then (1 : ℝ) else -1) 1 (by norm_num)
  (by intro x; cases x <;> norm_num) (by intro j; cases j <;> norm_num)
  (by
    intro j t
    have h := Real.cosh_le_exp_half_sq t
    rw [Real.cosh_eq] at h
    cases j <;> norm_num <;> linarith)
