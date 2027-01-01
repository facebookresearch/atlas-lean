/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.NegativeGREML.Sign
import Domains.Biology.StatisticalGenetics.NegativeGREML.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Distinguishing finite spectral checks for negative GREML -/

open Domains.Biology.StatisticalGenetics.NegativeGREML
open MathlibExt.Biology.StatisticalGenetics.GREMLREML
open scoped ENNReal

private noncomputable def d : Fin 2 → ℝ := ![1 / 2, 3 / 2]
private def z : Fin 2 → ℝ := ![3, 1]
private def singularLevels : Fin 2 → ℝ := ![0, 2]

-- Nonunit precision and a negative signed component must preserve the variance formula.
example : contrastVar d (components 2 (-1 / 2)) 1 = 3 / 2 ∧
    (2 : ℝ)⁻¹ * (1 + ((-1 / 2) / (1 - (-1 / 2))) * d 1) = 1 / 4 := by
  norm_num [contrastVar, components, d]

-- A singular spectrum is allowed at negative heritability but not at zero residual variance.
example : Admissible singularLevels (2, -1 / 2) ∧ ¬ Admissible singularLevels (2, 1) := by
  constructor
  · refine ⟨by norm_num, by norm_num, fun i => ?_⟩
    fin_cases i <;> norm_num [shape, singularLevels]
  · rw [admissible_one_iff]
    intro h
    have h₀ := h.2 0
    norm_num [singularLevels] at h₀

-- At zero residual variance, d/shape is constant but the actual slope weights are not.
example : slopeWeight d 1 0 = -1 ∧ slopeWeight d 1 1 = 1 / 3 ∧
    slopeWeight d 1 1 - slopeWeight d 1 0 = 4 / 3 ∧ scoreCov d z 1 = -52 / 9 := by
  norm_num [scoreCov, covariance, mean, weightedSquare, slopeWeight, shape,
    Fin.sum_univ_two, d, z]

-- Equation (4)'s unconverted covariance is zero at ψ=0, but the actual score is not.
example : scoreCov d z 0 = -2 ∧ profileScale d z 0 = 5 ∧
    covariance (fun i => (1 - 0) / shape d 0 i)
      (fun i => ((1 - 0) / shape d 0 i) * z i ^ 2) = 0 := by
  norm_num [scoreCov, covariance, mean, weightedSquare, slopeWeight, shape, profileScale,
    Fin.sum_univ_two, d, z]

-- The per-direction objective has a genuinely negative derivative at zero.
example : deriv (profileObjective d z) 0 = -1 / 5 := by
  have hs (i : Fin 2) : 0 < shape d 0 i := by simp [shape]
  have hW : 0 < profileScale d z 0 := by
    norm_num [profileScale, weightedSquare, mean, shape, Fin.sum_univ_two, z]
  rw [(hasDerivAt_profileObjective d z 0 hs hW).deriv]
  norm_num [scoreCov, covariance, mean, weightedSquare, slopeWeight, shape, profileScale,
    Fin.sum_univ_two, d, z]

-- The diagonal-inclusive HE slope uses the centered spectrum and its dispersion.
example : heSlope d z = -8 := by
  norm_num [heSlope, mean, Fin.sum_univ_two, d, z]

-- The two class means are 9 and 1, so the signed components are -8 and 13.
example : twoLevelREML d z (1 / 2) (3 / 2) = (-8, 13) := by
  have hA : classSet d (1 / 2) = {0} := by
    ext i
    fin_cases i <;> norm_num [classSet, d]
  have hB : classSet d (3 / 2) = {1} := by
    ext i
    fin_cases i <;> norm_num [classSet, d]
  norm_num [twoLevelREML, groupMean, groupCount, groupSS, hA, hB, z]

-- The repulsion denominator and its square are different at this fixture.
example : repulsionVariance (1 / 4) (1 / 2) 2 = 6 / 7 ∧
    deriv (repulsionVariance (1 / 4) (1 / 2)) 2 = -2 / 7 := by
  constructor
  · norm_num [repulsionVariance, repulsionDenom]
  · rw [(hasDerivAt_repulsionVariance (1 / 4) (1 / 2) 2 (by norm_num [repulsionDenom])).deriv]
    norm_num [repulsionDenom]

-- At α=1, t=0 the precision is zero, though a positive eigenvalue can still give a variance.
example : tiltedPrecision (1 / 4) 1 0 = 0 ∧ repulsionVariance (1 / 4) 1 2 = 3 / 5 := by
  norm_num [tiltedPrecision, repulsionVariance, repulsionDenom]

-- Asymmetric constants distinguish C₂ from C₃ and keep the edge correction nonzero.
example : separation 2 (1 / 4) (3 / 2) 4 2 = 1 / 78 := by
  norm_num [separation]

-- An exact identity spectrum gives the same likelihood at negative and positive ψ.
example : logLikelihood (fun _ => 1) z (2, -1 / 2) =
    logLikelihood (fun _ => 1) z (2, 3 / 4) := logLikelihood_identity z _ _ _

-- Even one zero eigenvalue contributes infinity, not the totalized real zero.
example (S : Spectrum) (i : Fin 2) (hi : S.eigen 1 i = 0) : inverseMoment S 1 = ⊤ :=
  inverseMoment_top_of_zero S 1 i hi
