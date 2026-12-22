/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevLebesgue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Polynomial Real
open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

-- The two nodes are 1 and -1, so both samples of x² are 1.
private theorem interpolate_sq_degree_one :
    Lagrange.interpolate (Finset.univ : Finset (Fin 2)) (fun j => Chebyshev.node 1 j)
      (fun j => Chebyshev.node 1 j ^ 2) = (1 : ℝ[X]) := by
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> norm_num [Chebyshev.node] at hij <;> rfl
  · simp
  · intro j _
    fin_cases j <;> norm_num [Chebyshev.node]

-- The linear interpolant of x² has error exactly 1 at the midpoint.
example : |(0 : ℝ) ^ 2 - (Lagrange.interpolate (Finset.univ : Finset (Fin 2))
    (fun j => Chebyshev.node 1 j) (fun j => Chebyshev.node 1 j ^ 2)).eval 0| = 1 := by
  rw [interpolate_sq_degree_one]
  norm_num

-- The constant 1/2 approximates x² with uniform error 1/2. Apply the near-best
-- bound with this comparator and the independently computed midpoint error.
example : (1 : ℝ) ≤ (2 + 2 / π * log 2) * (1 / 2) := by
  have hE (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : |y ^ 2 - (C (1 / 2)).eval y| ≤ 1 / 2 := by
    simp only [eval_C]
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg y],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]⟩
  have h := abs_sub_chebInterp_le_of_near_best (f := fun y => y ^ 2) (n := 1) (by decide)
    (q := C (1 / 2)) (by simp) hE (x := 0) (by norm_num)
  rw [interpolate_sq_degree_one] at h
  norm_num at h ⊢
  exact h
