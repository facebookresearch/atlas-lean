/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.SmoothedSeries
import Mathlib.Tactic.NormNum

/-! # Tests at a unit cutoff -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex

example (a : ℕ → ℂ) (s : ℂ) : smoothedSum a s 0 = 0 := by
  simp [smoothedSum]

-- At the cutoff one the entire integral is bounded by the truncation error.
example (a : ℕ → ℂ) (ha : LSeriesSummable a 2) :
    ‖vertical 2 2 (fun w => LSeries a w)‖ ≤ 3 * ∑' n, ‖LSeries.term a 2 n‖ := by
  have h := vertical_LSeries_bound (a := a) (s := 0) (by simpa using ha) 0 (R := 2) le_rfl
  norm_num [smoothedSum] at h
  exact h

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
