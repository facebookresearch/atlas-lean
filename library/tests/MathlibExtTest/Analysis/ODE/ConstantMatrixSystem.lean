/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases
import MathlibExt.Analysis.ODE.ConstantMatrixSystem

namespace MathlibExt.Analysis.ODE.ConstantMatrixSystem

open Set

-- A nonzero real column is stationary for the zero matrix, including at the endpoints.
example : IsSolutionOn (0 : Matrix (Fin 2) (Fin 2) ℝ) (Icc 0 1) (fun _ => ![1, 2]) := by
  intro t ht
  simpa only [Matrix.zero_mulVec] using
    (hasDerivAt_const t ![(1 : ℝ), 2]).hasDerivWithinAt (s := Icc 0 1)

-- This nondiagonal matrix couples only the second coordinate into the first one.
-- Time is real, but the coefficient and derivative in that coordinate are imaginary.
example : IsSolutionOn (!![0, Complex.I; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    (Icc 0 1) (fun t : ℝ => ![(t : ℂ) * Complex.I, 1]) := by
  rw [isSolutionOn_iff_components]
  intro t ht i
  fin_cases i
  · simpa [Fin.sum_univ_two] using
      (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).hasDerivWithinAt
        (s := Icc 0 1))
  · simpa [Fin.sum_univ_two] using
      ((hasDerivAt_const t (1 : ℂ)).hasDerivWithinAt (s := Icc 0 1))

-- A constant nonzero vector cannot solve x′ = x on all real times.
example : ¬ IsSolutionOn (1 : Matrix (Fin 1) (Fin 1) ℝ) univ (fun _ => ![1]) := by
  intro h
  have h₁ : HasDerivAt (fun _ : ℝ => ![(1 : ℝ)]) ![1] 0 := by
    simpa only [hasDerivWithinAt_univ, Matrix.one_mulVec] using h 0 (mem_univ _)
  have hzero := (hasDerivAt_const (0 : ℝ) ![(1 : ℝ)]).unique h₁
  have hbad := congrFun hzero 0
  exact zero_ne_one hbad

-- No derivative is required on an empty time set.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ → Fin 2 → ℝ) :
    IsSolutionOn A ∅ x := by
  simp [IsSolutionOn, IsIntegralCurveOn]

end MathlibExt.Analysis.ODE.ConstantMatrixSystem
