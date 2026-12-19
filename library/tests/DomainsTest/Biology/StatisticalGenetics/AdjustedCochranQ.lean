/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AdjustedCochranQ
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MendelianRandomization

-- Opposite-signed slopes and two nonzero covariances: the denominators are 17 and 11.
example : adjustedCochranQ 2 (-1) ![6, 1] ![1, 2] ![2, -1] ![2, 1] ![4, 1] ![3, 2] ![1, -1] =
    668 / 187 := by
  norm_num [adjustedCochranQ, adjustedVariance, Fin.sum_univ_two]

-- Omitting covariance in a three-sample design still retains both exposure variance terms.
example (a b vy v₁ v₂ : ℝ) : adjustedVariance a b vy v₁ v₂ 0 = vy + a ^ 2 * v₁ + b ^ 2 * v₂ := by
  simp [adjustedVariance]

-- At a zero denominator a nonzero observed residual contributes zero by Lean's convention.
example : adjustedCochranQ (ι := Fin 1) 1 1 (fun _ ↦ 3) 0 0 0 0 0 0 = 0 := by
  simp [adjustedCochranQ, adjustedVariance]
