/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-pass shifted softmax model

Use different errors in the subtraction, exponential, accumulation, denominator, and division
stages. The middle summand is skipped, and the remaining summands are accumulated in index order.
-/

namespace Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax

example : roundedSum (1 : Fin 3) (fun i => if i = 0 then 3 else if i = 1 then 5 else 7)
    (fun i => if i = 0 then 1 / 4 else if i = 1 then 1 / 5 else -(1 / 4)) = 129 / 16 := by
  rw [roundedSum_eq]
  norm_num [List.finRange_succ]

private noncomputable def errors : Errors 2 where
  subtract := fun _ => 1 / 2
  exp := fun i => if i = 0 then 1 / 4 else -(1 / 4)
  addWeight := fun _ => 1 / 5
  addOne := fun i => if i = 0 then 0 else 1 / 4
  divide := fun i => if i = 0 then 0 else 1 / 2

example : roundedWeight (fun i : Fin 2 => if i = 0 then 0 else 1) 1 errors 0 =
    Real.exp (-(3 / 2)) * (5 / 4) := by
  rw [roundedWeight_eq]
  norm_num [errors]

example : eval (fun _ : Fin 2 => 0) 1 errors 1 = 9 / 25 := by
  rw [eval_apply, roundedSum_eq]
  simp only [roundedWeight_eq]
  norm_num [errors, List.finRange_succ]

end Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax
