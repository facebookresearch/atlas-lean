/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NormalHoldoutRiskPrecisionSplit
import Mathlib.Tactic

open InformationTheory

-- With six observations the optimum uses two for fitting and four for testing.
-- The normalized variance is at least one third at every continuous feasible split.
example (x : ℝ) (hx : x ∈ Set.Icc (2:ℝ) 6) :
    1/3≤(x^2+(6+1-x)-1)/((6+1-x)*x^2) := by
  obtain ⟨q,_,_,root,_,_,opt⟩ := (normal_holdout_risk_precision_split 6 (by norm_num)).2
  have eq := (root 3 (by constructor <;> norm_num)).mp (by norm_num)
  have h := (opt x hx).1; rw [←eq] at h
  convert h using 1; norm_num
