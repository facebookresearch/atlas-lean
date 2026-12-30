/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.SquaredKernel
import Mathlib.Tactic.NormNum

/-! # The kernel at the cutoff and below it -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example : ‖vertical 2 2 (fun _ => 1)‖ ≤ 3 := by
  have h := squared_kernel (R := 2) le_rfl 0
  norm_num at h
  exact h

example (R : ℝ) (hR : 2 ≤ R) :
    ‖vertical R 2 (fun w => Complex.exp (-w))‖ ≤ 6 * Real.exp (-2) / R := by
  simpa using squared_kernel hR (-1)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
