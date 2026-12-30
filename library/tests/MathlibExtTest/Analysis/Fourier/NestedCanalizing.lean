/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Analysis.Fourier.NestedCanalizing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for sensitivity in layer form -/

open BooleanCube Finset

-- With a single two-bit layer only one input passes both literals.
example (a : BoolCube 2) :
    (#{x | nestedCanalizing 1 (fun _ => 0) a x = true} : ℝ) = 1 := by
  have h := nestedCanalizing_activities (r := 1) (fun _ : Fin 2 => 0) a false
    (by decide) (by decide) (by intro j hj; interval_cases j; decide) (by decide)
  rw [h.1]
  norm_num [sum_Ico_eq_sum_range, sum_range_succ]

private def splitThree (i : Fin 3) : ℕ := if i = 0 then 0 else 1

-- The exceptional value of the outer bit is true. If it passes, the inner
-- conjunction must fail; if it does not pass, the inner layer is irrelevant.
example : nestedCanalizing 2 splitThree ![true, false, false] ![false, false, true] = true := by
  decide

example : nestedCanalizing 2 splitThree ![true, false, false] ![false, true, true] = false := by
  decide

example : nestedCanalizing 2 splitThree ![true, false, false] ![true, false, true] = false := by
  decide

-- A singleton outer layer followed by two bits has sensitivity greater than one,
-- independent of the signs of the literals and of the output flip.
example (a : BoolCube 3) (b : Bool) :
    boolTotalInfluence (fun x => cubeVal (nestedCanalizing 2 splitThree a x ^^ b)) = 5 / 4 := by
  have h := nestedCanalizing_activities (r := 2) splitThree a b (by decide) (by decide)
    (by intro j hj; interval_cases j <;> decide) (by decide)
  have h₀ : #{i | splitThree i = 0} = 1 := by decide
  have h₁ : #{i | splitThree i = 1} = 2 := by decide
  rw [h.2.2.2.1]
  norm_num [sum_Ico_eq_sum_range, sum_range_succ, h₀, h₁]
