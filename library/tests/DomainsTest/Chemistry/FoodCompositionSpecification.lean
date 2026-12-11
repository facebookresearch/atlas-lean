/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.FoodCompositionSpecification
import Mathlib.Tactic.NormNum

/-! # Regression checks for inclusive moisture tolerance limits -/

open WantedExt.Chemistry.FoodCompositionSpecification

private def readingRule := simple_acceptance 29 31 (by norm_num) (by norm_num) (by norm_num)

example : readingRule.val 29 := (readingRule.property 29).2 (by norm_num [Set.mem_Icc])

example : readingRule.val 31 := (readingRule.property 31).2 (by norm_num [Set.mem_Icc])

example : ¬ readingRule.val 28 := by
  rw [readingRule.property]
  norm_num [Set.mem_Icc]
