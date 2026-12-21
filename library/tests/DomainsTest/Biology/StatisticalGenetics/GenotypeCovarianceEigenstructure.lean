/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GenotypeCovarianceEigenstructure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the genotype covariance eigenstructure
-/

open Matrix WantedExt.Biology.GenotypeCovarianceEigenstructureWanted

-- Two samples from the first population and one from the second. Unequal drift
-- coefficients distinguish the within-population and between-population eigenvalues.
private def pop : Fin 3 → Fin 2 := ![0, 0, 1]

private noncomputable def drift : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 4, 1 / 2]

example : closedForm pop drift 3 *ᵥ ![1, -1, 0] = (3 / 4 : ℝ) • ![1, -1, 0] := by
  simp only [closedForm, ← mulVec_mulVec, sampleCenter, uncenteredForm, sub_mulVec, one_mulVec,
    two_nsmul, add_mulVec]
  ext i
  fin_cases i <;> norm_num [driftCoeff, pop, drift, mulVec, dotProduct, Fin.sum_univ_three,
    diagonal_apply, vecHead, vecTail, Function.comp_def]

example : closedForm pop drift 3 *ᵥ ![1, 1, -2] = (19 / 12 : ℝ) • ![1, 1, -2] := by
  simp only [closedForm, ← mulVec_mulVec, sampleCenter, uncenteredForm, sub_mulVec, one_mulVec,
    two_nsmul, add_mulVec]
  ext i
  fin_cases i <;> norm_num [driftCoeff, pop, drift, mulVec, dotProduct, Fin.sum_univ_three,
    diagonal_apply, vecHead, vecTail, Function.comp_def]

-- Centering eliminates all variation with just one sample, regardless of its law.
example {Ω : Type*} [MeasurableSpace Ω] (C : Ω → Fin 1 → ℕ) (μ : MeasureTheory.Measure Ω)
    (P : ℝ) : scaledCov C μ P = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scaledCov, centeredCov, centeredCount, ProbabilityTheory.covariance]
