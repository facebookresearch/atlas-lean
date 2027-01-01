/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.StatisticalGenetics.RelatednessDisequilibrium
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.RelatednessDisequilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℝ}

-- The direct component need not be constant when the phenotype has zero variance.
example : directHeritability D 0 μ = 0 := by
  simp [directHeritability]

-- With identical direct and environmental components the covariance contributes half the total.
example [IsProbabilityMeasure μ] (hD : MemLp D 2 μ) :
    Var[D + D + (fun _ ↦ 0); μ] = 4 * Var[D; μ] := by
  rw [variance_decomposition hD hD (memLp_const 0) (covariance_const_right 0)
    (covariance_const_right 0), covariance_self hD.aemeasurable]
  change _ + Var[(0 : Ω → ℝ); μ] = _
  rw [variance_zero]
  ring

-- A negative cross coefficient can cancel the two component variances on the diagonal.
example : rdrCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0 1 1 (-2) 0 0 = 0 := by
  simp only [rdrCov, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.zero_apply, smul_eq_mul]
  norm_num

-- A shared residual contributes off the diagonal even at zero relatedness.
example : rdrCov (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (Matrix.of fun _ _ ↦ 3) 1 2 0 0 1 = 3 := by
  norm_num [rdrCov]

-- At half the parental relatedness the deviation vanishes.
example {ι : Type*} (P : Matrix ι ι ℝ) : disequilibrium ((1 / 2 : ℝ) • P) P = 0 := by
  simp [disequilibrium]
