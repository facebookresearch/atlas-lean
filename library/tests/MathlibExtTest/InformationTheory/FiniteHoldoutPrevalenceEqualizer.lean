/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiniteHoldoutPrevalenceEqualizer
import Mathlib.Tactic

open InformationTheory

-- Inspecting five of ten entries forces slope 1/2 and intercept 1/4 at minimax risk.
example (u b : ℝ) :
    (∀ j : ℕ,j≤10 → let p := (j:ℝ)/10
      (b-(1-u)*p)^2+(1/9)*(u+1)^2*p*(1-p)≤1/16) ↔ u=1/2 ∧ b=1/4 := by
  have h := (finite_holdout_prevalence_equalizer 5 5 (by decide) (by decide)).2.2.2.1 u b
  convert h using 1 <;> norm_num [Real.sqrt_div]
