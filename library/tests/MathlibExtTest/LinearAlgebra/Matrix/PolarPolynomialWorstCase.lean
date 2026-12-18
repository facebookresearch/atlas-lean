/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialWorstCase
import Mathlib.Tactic.NormNum

/-! Tests of attainment of the worst-case error on tall and wide matrices. -/

open Matrix Polynomial Set
open scoped Matrix.Norms.L2Operator

private abbrev admissible (m n : ℕ) (l u : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) := {A |
  ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
    (s : Fin (min m n) → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ A = U * diagonal s * Vᵀ ∧
      ∀ i, s i ∈ Icc l u}

-- For p(x) = x³ on [1,2], some tall matrix attains error 7 and no admissible one exceeds it.
example : IsGreatest ((fun A => ‖A.polarFactor - oddPolarPolynomialEval X A‖) ''
    admissible 3 2 1 2) 7 := by
  obtain ⟨e, he, hs⟩ := oddPolarPolynomialEval_worst_case X (m := 3) (n := 2) (l := 1) (u := 2)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have h7 : IsGreatest ((fun x => |1 - oddPolarScalarEval X x|) '' Icc (1 : ℝ) 2) 7 := by
    refine ⟨⟨2, by norm_num, by norm_num [oddPolarScalarEval]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hl : (1 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx.1 3
    have hu : x ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 3
    rw [abs_le]; simp only [oddPolarScalarEval, eval_X]; constructor <;> nlinarith
  exact hs.unique h7 ▸ he

-- On the singleton interval {2}, p(x) = x/2 gives zero error, also in the wide case.
example : IsGreatest ((fun A => ‖A.polarFactor - oddPolarPolynomialEval (C (1/2)) A‖) ''
    admissible 2 4 2 2) 0 := by
  obtain ⟨e, he, hs⟩ := oddPolarPolynomialEval_worst_case (C (1/2)) (m := 2) (n := 4)
    (l := 2) (u := 2) (by decide) (by decide) (by norm_num) le_rfl
  have h0 : IsGreatest ((fun x => |1 - oddPolarScalarEval (C (1/2)) x|) '' Icc (2 : ℝ) 2) 0 := by
    rw [Icc_self, image_singleton]
    norm_num [oddPolarScalarEval, IsGreatest, upperBounds]
  exact hs.unique h0 ▸ he
