/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.ShiftFactor

/-! # Empty variance sum and empty shift product -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} (β α : Fin m → ℝ) {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ (3 * L) ^ (∑ j, β j ^ 2) * shiftFactor β α L := by
  simpa using exp_sum_variance_le hL β α ∅

example (t L : ℝ) : shiftFactor (m := 1) (fun _ => 2) (fun _ => t) L = 1 := by
  simp [shiftFactor]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
