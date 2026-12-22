/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.HurdleModel
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open Domains.Biology.Omics.HurdleModel Domains.Biology.Omics.CellularDetectionRate
  ProbabilityTheory Cslib.MachineLearning.LogisticSVM
open scoped NNReal Matrix

-- A zero value is undetected: its likelihood is one minus the detection probability.
example (η μ : ℝ) (v : ℝ≥0) : hurdleLikelihood η μ v 0 = 1 - Real.sigmoid η := by
  simp [hurdleLikelihood]

-- A negative value counts as undetected too.
example (η μ : ℝ) (v : ℝ≥0) : hurdleLikelihood η μ v (-1) = 1 - Real.sigmoid η := by
  simp [hurdleLikelihood]

-- A detected value has the detection probability times the Gaussian density.
example (η μ : ℝ) (v : ℝ≥0) :
    hurdleLikelihood η μ v 2 = Real.sigmoid η * gaussianPDFReal μ v 2 := by
  simp [hurdleLikelihood]

-- With zero variance the Gaussian density is zero, so a detected value has likelihood zero.
example (η μ y : ℝ) (hy : 0 < y) : hurdleLikelihood η μ 0 y = 0 := by
  simp [hurdleLikelihood, hy]

-- The log-likelihood of an empty set of cells is zero.
example (X : Matrix (Fin 0) (Fin 2) ℝ) (y : Fin 0 → ℝ) (βD βC : Fin 2 → ℝ) (v : ℝ≥0) :
    hurdleLogLikelihood X y βD βC v = 0 := by
  simp [hurdleLogLikelihood]

-- Two cells and two genes: cell 0 detects one gene of two, cell 1 both.
private def expr2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 1, 2]

-- One further covariate per cell.
private def W2 : Matrix (Fin 2) (Fin 1) ℝ := !![5; 7]

-- The extra column of the design holds the detection rate at threshold zero.
example : detectionRateDesign W2 expr2 0 (by decide) 0 (Sum.inr 0) = 1 / 2 := by
  simp only [detectionRateDesign, Matrix.fromCols_apply_inr, Matrix.replicateCol_apply]
  rw [cellularDetectionRate_eq_indicator_average]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [expr2]

example : detectionRateDesign W2 expr2 0 (by decide) 1 (Sum.inr 0) = 1 := by
  simp only [detectionRateDesign, Matrix.fromCols_apply_inr, Matrix.replicateCol_apply]
  rw [cellularDetectionRate_eq_indicator_average]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [expr2]

-- The other columns are those of the covariate matrix.
example : detectionRateDesign W2 expr2 0 (by decide) 1 (Sum.inl 0) = 7 := by
  simp [detectionRateDesign, W2]

-- The splitting applies to the model of gene 1 with the detection-rate design.
example (βD βC : Fin 1 ⊕ Fin 1 → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hurdleLogLikelihood (detectionRateDesign W2 expr2 0 (by decide)) (fun i ↦ expr2 i 1) βD βC v =
      -logisticNLL (detectionRateDesign W2 expr2 0 (by decide))
          (fun i ↦ if 0 < expr2 i 1 then 1 else 0) βD +
        ∑ i with 0 < expr2 i 1, Real.log
          (gaussianPDFReal ((detectionRateDesign W2 expr2 0 (by decide) *ᵥ βC) i) v (expr2 i 1)) :=
  hurdleLogLikelihood_eq_neg_logisticNLL_add _ _ _ _ hv

-- One detected cell with a zero variance: the log-likelihood is `log 0 = 0`, while the split
-- form is `-log 2`, so the splitting needs a nonzero variance.
private def X1 : Matrix (Fin 1) (Fin 1) ℝ := !![1]

private def y1 : Fin 1 → ℝ := ![1]

example :
    hurdleLogLikelihood X1 y1 0 0 0 ≠
      -logisticNLL X1 (fun i ↦ if 0 < y1 i then 1 else 0) 0 +
        ∑ i with 0 < y1 i, Real.log (gaussianPDFReal ((X1 *ᵥ 0) i) 0 (y1 i)) := by
  simp [hurdleLogLikelihood, hurdleLikelihood, logisticNLL, y1]
  norm_num

-- The unnormalized density, for the standard Gaussian part and detection probability one half.
example :
    ∫⁻ y, ENNReal.ofReal (hurdleLikelihood 0 0 1 y)
        ∂(MeasureTheory.Measure.dirac 0 + MeasureTheory.volume.restrict (Set.Ici 0)) < 1 :=
  (gaussianReal_Iic_pos_and_lintegral_hurdleLikelihood_lt_one 0 0 one_ne_zero).2
