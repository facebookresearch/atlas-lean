/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PowerLawEnrichmentCalibration
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for power-law calibration and spillover compensation -/

namespace DomainsTest.Biology.Omics.PowerLawEnrichmentCalibration

open Domains.Biology.Omics.PowerLawEnrichmentCalibration
open MathlibExt.Analysis.Optimization.NonnegativeLeastSquares Matrix

private def raw : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i ↦ if i = 0 then ![-7, -10007, 9993] else ![-40, -40, -40]

private theorem raw_min : rowMinimum (by decide : 0 < 3) (raw 0) = -10007 := by
  apply le_antisymm
  · exact rowMinimum_le (by decide) (raw 0) 1
  · apply Finset.le_inf'
    intro j _
    fin_cases j <;> norm_num [raw]

private theorem const_min : rowMinimum (by decide : 0 < 3) (raw 1) = -40 := by
  apply le_antisymm
  · exact rowMinimum_le (by decide) (raw 1) 0
  · apply Finset.le_inf'
    intro j _
    fin_cases j <;> norm_num [raw]

private noncomputable def score (p v₁ v₂ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  calibratedScore (by decide) raw (fun _ ↦ p) (fun _ ↦ v₁) (fun _ ↦ v₂)

-- The minimum is the middle sample of the first row. The other row has a different baseline.
private theorem defaultScores :
    score 2 2 4 0 0 = 1 / 2 ∧ score 2 2 4 0 1 = 0 ∧ score 2 2 4 0 2 = 2 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- A real exponent rather than a natural exponent: the last sample has normalized excess four.
private theorem fractionalPower : score (1 / 2) 2 4 0 2 = 1 / 4 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale, ← Real.sqrt_eq_rpow]

-- Both calls index the same entry. Doubling the default divisor quarters its quadratic score.
private theorem explicitScale :
    calibratedScore (by decide) raw (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 4) 0 0 = 1 / 2 ∧
    calibratedScore (by decide) raw (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 4) 0 0 10000 = 1 / 8 := by
  simp only [calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- All the samples of a constant row score zero. The training baseline is not an absolute fraction.
private theorem constantRow (j : Fin 3) : score 2 2 4 1 j = 0 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, const_min]
  fin_cases j <;> norm_num [raw, xCellScale]

private theorem baselineNotFraction : score 2 2 4 0 1 ≠ 1 / 125 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- With positive parameters the minimum scores zero, and two strictly ordered samples stay ordered.
private theorem zeroAndStrictOrder : score 2 2 4 0 1 = 0 ∧ score 2 2 4 0 0 < score 2 2 4 0 2 := by
  constructor
  · apply (calibratedScore_eq_zero_iff xCellScale_pos (by norm_num) (by norm_num) (by norm_num)).2
    rw [raw_min]
    norm_num [raw]
  · apply (calibratedScore_lt_iff xCellScale_pos (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [raw]

-- At the smallest admissible cohort size, every raw score is its own baseline and scores zero.
private theorem singletonScore (a : ℝ) :
    calibratedScore (by decide : 0 < 1) (of fun (_ _ : Fin 1) ↦ a)
    (fun _ ↦ 2) (fun _ ↦ 3) (fun _ ↦ 4) 0 0 = 0 := by
  apply (calibratedScore_eq_zero_iff xCellScale_pos (by norm_num) (by norm_num) (by norm_num)).2
  obtain ⟨j, hj⟩ := rowMinimum_attained (by decide : 0 < 1) (fun _ ↦ a)
  exact hj

-- A nonvacuous ideal response at fraction 1/8, inside the paper's fitting range.
private theorem idealRecovery : score 2 4 8 0 0 = 1 / 8 := by
  apply calibratedScore_eq_abundance xCellScale_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [raw_min]
  norm_num [raw, xCellScale, ← Real.sqrt_eq_rpow]

-- Translate only the first row; the general invariance includes negative offsets.
private theorem rowOffsets :
    calibratedScore (by decide) (of fun i j ↦ raw i j + (if i = 0 then -31 else 0))
    (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 4) = score 2 2 4 :=
  calibratedScore_add_row_offsets _ raw _ _ _ xCellScale _

-- At exponent zero even the minimum scores 1/8; a negative exponent reverses positive scores.
private theorem nonpositivePowers :
    score 0 2 4 0 1 = 1 / 8 ∧ score (-1) 2 4 0 2 < score (-1) 2 4 0 0 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- Either zero divisor collapses a nonminimal score. One negative divisor flips its sign.
private theorem invalidDivisors : score 2 0 4 0 0 = 0 ∧ score 2 2 0 0 0 = 0 ∧
    score 2 (-2) 4 0 0 = -(1 / 2) ∧ score 2 2 (-4) 0 0 = -(1 / 2) := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- A positive linear slope alone cannot imply exact fraction recovery without the raw response law.
private theorem slopeAloneInsufficient : score 2 4 8 0 2 ≠ 1 / 8 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

private def reference : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![8, 6], ![1, 4]]

private noncomputable def K := spilloverMatrix reference (fun _ _ ↦ true)

-- Different diagonals distinguish row normalization from column normalization. The upper entry
-- saturates the cap before attenuation; the lower entry does not. The diagonal is never halved.
private theorem normalizedEntries : K 0 0 = 1 ∧ K 1 1 = 1 ∧ K 0 1 = 1 / 4 ∧ K 1 0 = 1 / 8 := by
  norm_num [K, spilloverMatrix, reference, Matrix.diag, min_def]

private theorem maskAndAttenuation : spilloverMatrix reference (fun _ _ ↦ false) 1 0 1 = 0 ∧
    spilloverMatrix reference (fun _ _ ↦ true) 0 0 1 = 0 ∧
    spilloverMatrix reference (fun _ _ ↦ true) 0 1 1 = 1 := by
  norm_num [spilloverMatrix, reference, Matrix.diag]

-- Parents 0 and 1; children 2,3 share parent 0; child 4 has parent 1.
private def hierarchy : Fin 5 → Option (Fin 5) := ![none, none, some 0, some 0, some 1]

private theorem hierarchyMask :
    compensationAllowed hierarchy 0 1 = true ∧
    compensationAllowed hierarchy 1 2 = false ∧
    compensationAllowed hierarchy 2 0 = false ∧ compensationAllowed hierarchy 2 1 = true ∧
    compensationAllowed hierarchy 2 3 = true ∧ compensationAllowed hierarchy 2 4 = false := by
  decide

-- A feasible, non-unit-sum vector fits a nonsymmetric spillover system exactly. Its second
-- observed coordinate is spillover, not a second nonzero compensated coordinate.
private theorem exactSpillover : IsSolution K ![2, 1 / 4] ![2, 0] := by
  apply isSolution_of_exact
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, K,
      spilloverMatrix, reference, Matrix.diag, min_def]

-- The same spillover matrix admits a nonnegative fit minimizing the residual in each sample.
private theorem columnwiseCompensation : ∃ X : Matrix (Fin 2) (Fin 3) ℝ, ∀ j,
    IsSolution K (fun i ↦ score 2 2 4 i j) (fun i ↦ X i j) := by
  apply exists_compensatedScores
  · apply spilloverMatrix_nonneg _ _ (by norm_num)
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [reference]
  · intro i
    apply spilloverMatrix_diag
    fin_cases i <;> norm_num [reference, Matrix.diag]

-- An entry with once-calibrated response equal to its positive reference divisor scores one.
private theorem referenceScore : score 2 2 2 0 0 = 1 := by
  apply calibratedScore_eq_one_of_reference (by norm_num) (by norm_num)
  simp only [shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- A singleton has a minimum but no within-row variation.
private theorem singletonMinimum (a : Fin 1 → ℝ) : rowMinimum (by decide) a = a 0 := by
  obtain ⟨j, hj⟩ := rowMinimum_attained (by decide : 0 < 1) a
  simpa [Subsingleton.elim j 0] using hj.symm

-- At scale zero total division collapses the transform; with a negative scale and unit
-- exponent even a positive raw excess becomes negative.
private theorem nonpositiveScales :
    calibratedScore (by decide) raw (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 0 0 0 = 0 ∧
    calibratedScore (by decide) raw (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 0 0 (-5000) = -1 / 4 := by
  simp only [calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw]

end DomainsTest.Biology.Omics.PowerLawEnrichmentCalibration
