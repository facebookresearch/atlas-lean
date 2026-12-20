/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchAdmissibleBagLowerBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for the admissible bridge bag lower bound -/

open Finset MetaMathlibExt.BridgeTorchGeneralizations

private def repeatedTripBag : Multiset (Finset ℕ) :=
  {1, 2, 3} ::ₘ {1, 2, 3} ::ₘ {1, 4} ::ₘ {1, 5} ::ₘ {6} ::ₘ {7} ::ₘ 0

-- At the first allowed value, a repeated trip contributes twice to the excess.
example : (50 / 3 : ℝ) ≤ bagWeight 7 repeatedTripBag := by
  have hF : IsAdmissibleBag 7 repeatedTripBag := by
    refine ⟨?_, ?_, by decide⟩
    · intro T hT
      simp only [repeatedTripBag, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      obtain ⟨hi1, hi7⟩ := Finset.mem_Icc.mp hi
      interval_cases i <;> first
      | exact ⟨{1, 2, 3}, by decide, by decide⟩
      | exact ⟨{1, 4}, by decide, by decide⟩
      | exact ⟨{1, 5}, by decide, by decide⟩
      | exact ⟨{6}, by decide, by decide⟩
      | exact ⟨{7}, by decide, by decide⟩
  have h := bagWeight_ge_of_isAdmissibleBag 7 (by decide) _ hF
  convert h using 1
  norm_num
