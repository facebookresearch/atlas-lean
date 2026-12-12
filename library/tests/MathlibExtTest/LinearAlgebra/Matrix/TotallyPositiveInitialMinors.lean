/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.LinearAlgebra.Matrix.TotallyPositiveInitialMinors

/-!
# Tests of the Gasca–Peña criterion

For a real `2 × 2` matrix the initial minors are the entries `A 0 0`, `A 0 1`, `A 1 0` and the
determinant; the criterion recovers the remaining entry `A 1 1` and total positivity of
`!![1, 1; 1, 2]`.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.TotallyPositiveInitialMinors

open MetaMathlibExt

/-- The criterion for a `2 × 2` matrix, from its three initial entries and its determinant. -/
lemma hasPositiveMinors_of_two (A : Matrix (Fin 2) (Fin 2) ℝ) (h00 : 0 < A 0 0)
    (h01 : 0 < A 0 1) (h10 : 0 < A 1 0) (hdet : 0 < A.det) : Matrix.HasPositiveMinors A := by
  rw [hasPositiveMinors_iff_initial_minors_pos]
  intro k i₀ j₀ hi hj h
  have hk : k ≤ 2 := by omega
  have hi₀ : i₀ ≤ 2 := by omega
  have hj₀ : j₀ ≤ 2 := by omega
  interval_cases k <;> interval_cases i₀ <;> interval_cases j₀ <;>
    first | omega | simp_all [Matrix.det_unique, Matrix.det_fin_two]

/-- The entry $A_{11}$ is not an initial minor, but the criterion makes it positive. -/
example (A : Matrix (Fin 2) (Fin 2) ℝ) (h00 : 0 < A 0 0) (h01 : 0 < A 0 1) (h10 : 0 < A 1 0)
    (hdet : 0 < A.det) : 0 < A 1 1 :=
  (hasPositiveMinors_of_two A h00 h01 h10 hdet).entry_pos 1 1

example : Matrix.HasPositiveMinors !![(1 : ℝ), 1; 1, 2] :=
  hasPositiveMinors_of_two _ (by simp) (by simp) (by simp) (by simp [Matrix.det_fin_two])

end MathlibExtTest.LinearAlgebra.Matrix.TotallyPositiveInitialMinors
