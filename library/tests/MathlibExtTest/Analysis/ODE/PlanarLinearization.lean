/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PlanarLinearization
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for linearizations of vector fields on `ℝ × ℝ`

* The map `(u, v) ↦ (2 u, u + 3 v)` has eigenvalues exactly `2` and `3`.
* The linear field `(x, y) ↦ (-x, x - y)` has the Hurwitz matrix `!![-1, 0; 1, -1]`, so the
  origin is locally exponentially stable.
-/

namespace MathlibExtTest.Analysis.ODE.PlanarLinearization

open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)
open MathlibExt.Analysis.ODE.PlanarLinearization

example (μ : ℝ) :
    Module.End.HasEigenvalue
      ((((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ + (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) :
          ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔ μ = 2 ∨ μ = 3 :=
  hasEigenvalue_iff_of_apply (k := 1) (fun u v => by simp) μ

example : IsLocallyExponentiallyStable
    ((((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ) 0 := by
  refine isLocallyExponentiallyStable_of_hasFDerivAt (a := -1) (b := 0) (c := 1) (d := -1)
    (map_zero _) (ContinuousLinearMap.hasFDerivAt _) (fun u v => by ext <;> simp; ring) ?_
  have hlow : (!![(-1 : ℝ), 0; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · simp
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  rw [hlow.isHurwitz_iff]
  intro i
  fin_cases i <;> norm_num

end MathlibExtTest.Analysis.ODE.PlanarLinearization
