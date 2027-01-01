/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LogSeries
import Mathlib.Tactic.NormNum

/-! # Tests at a negative value and the exceptional coefficient at one -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments ArithmeticFunction

-- No choice of branch on the negative real axis is required.
example : HasDerivAt (fun t : ℝ => Real.log |t|) (-1) (-1) := by
  simpa using horizontal_log_norm (f := id) (x := -1) (z := 0)
    differentiableAt_id (by simp)

example (s : ℂ) (l : ℝ) :
    HasDerivAt (fun z => smoothedSum logCoeff z l)
      (-smoothedSum (fun n => (vonMangoldt n : ℂ)) s l) s := by
  rw [← logMul_logCoeff]
  exact hasDerivAt_smoothedSum ..

example : logCoeff 1 = 0 := by simp [logCoeff]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
