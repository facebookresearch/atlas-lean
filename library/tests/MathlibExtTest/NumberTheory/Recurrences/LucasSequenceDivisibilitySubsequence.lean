/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilitySubsequence

/-! # Tests for Lucas subsequence parameters -/

open MetaMathlibExt

-- At step zero the parameters are (2, 1), even when the original second parameter is negative.
example (L : LucasSequenceParams) : (lucasSubParams L 0).p = 2 ∧ (lucasSubParams L 0).q = 1 := by
  simp [lucasSubParams, lucasV_zero]

-- The step-three Fibonacci sequence has parameters (4, -1) and scale factor F₃ = 2.
example (k : ℕ) : lucasU fibonacciLucasParams (3 * k) = 2 * lucasU ⟨4, -1, by decide⟩ k := by
  simpa only [show lucasU fibonacciLucasParams 3 = 2 by decide,
    show lucasSubParams fibonacciLucasParams 3 = ⟨4, -1, by decide⟩ by rfl] using
    lucasU_mul_eq fibonacciLucasParams 3 k
