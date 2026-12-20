/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TwoStagePenalizedLSGRN
import Mathlib.Tactic.NormNum

/-! # Checks for the two-stage gene regulatory estimator -/

open Matrix GeneRegulatoryNetwork.TwoStage
open MathlibExt.Probability.Statistics.LinearModel

-- A marker with a nonzero own-gene effect may not contribute to the profiled error.
example (Y : Matrix (Fin 2) (Fin 1) ℝ) (τ : Fin 1 → ℝ) :
    objective (1 : Matrix (Fin 2) (Fin 2) ℝ) Y 0 Finset.univ τ 3 0 0 = 0 := by
  let C := cisDesign (1 : Matrix (Fin 2) (Fin 2) ℝ) Finset.univ
  have hC : C * Cᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, cisDesign, Matrix.mul_apply,
      Finset.sum_coe_sort, Fin.sum_univ_two, Matrix.one_apply]
  have hG : Cᵀ * C = 1 := by
    ext i j
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    fin_cases i <;> fin_cases j <;> norm_num [C, cisDesign, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]
  have hH : residualMatrix C = 0 := by
    rw [residualMatrix, olsMatrix_eq, hG, inv_one, Matrix.one_mul, hC, sub_self]
  change WeightedLasso.loss (residualMatrix C * _) (residualMatrix C *ᵥ _) _ _ = _
  rw [hH, Matrix.zero_mul, Matrix.zero_mulVec]
  simp [WeightedLasso.loss]

-- The non-target column has expression six; tuning one halves it for the scalar unit design.
example : fittedRegulators (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.of fun _ => ![7, 6]) (0 : Fin 2) (fun _ => 1) 0 ⟨1, by decide⟩ = 3 := by
  norm_num [fittedRegulators, Cslib.MachineLearning.LeastSquares.ridgeEstimate,
    Matrix.inv_subsingleton, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    Matrix.one_apply, Ring.inverse_eq_inv]
  norm_num [Matrix.ofNat_apply]

-- A pilot of magnitude two gives inverse weight one half when δ = 1.
example (k : Fin 2) (j : {i : Fin 2 // i ≠ k}) :
    adaptiveWeights k (fun _ => Units.mk0 (2 : ℝ) (by norm_num)) 1 j = 1 / 2 := by
  norm_num [adaptiveWeights, Real.rpow_neg_one]

/-! ## Two individuals, two genes, and a single cis marker -/

private abbrev Design := Matrix (Fin 2) (Fin 2) ℝ
private abbrev Regulator := {j : Fin 2 // j ≠ 0}
private def regulator : Regulator := ⟨1, by decide⟩
private def expression : Design := !![7, 4; 3, 2]
private def cis : Finset (Fin 2) := {0}

private theorem scalar_smoother {t : ℝ} (ht : 0 < t) :
    RidgeRegression.smoother (1 : Design) t = (1 + t)⁻¹ • 1 := by
  let _ := invertibleOfNonzero (show 1 + t ≠ 0 by linarith)
  have h : (1 : Design) + t • 1 = (1 + t) • (1 : Design) := by rw [add_smul, one_smul]
  simp only [RidgeRegression.smoother, transpose_one, Matrix.one_mul, Matrix.mul_one, h]
  rw [Matrix.inv_smul (1 : Design) (1 + t) (by simp), inv_one, invOf_eq_inv]

-- Both coordinates have the same ridge shrinkage, so the GCV score is constant on t > 0.
private theorem one_mem_gcv (y : Fin 2 → ℝ) : 1 ∈ RidgeRegression.gcvTuning (1 : Design) y := by
  refine ⟨by norm_num, isMinOn_iff.mpr fun t ht => ?_⟩
  have score (u : ℝ) (hu : 0 < u) :
      let P := RidgeRegression.smoother (1 : Design) u
      let r := y - P *ᵥ y
      (r ⬝ᵥ r) / ((Fintype.card (Fin 2) : ℝ) - P.trace) ^ 2 = (y ⬝ᵥ y) / 4 := by
    dsimp only
    rw [scalar_smoother hu, smul_mulVec, one_mulVec, trace_smul, trace_one]
    set s := (1 + u)⁻¹
    have hs : s < 1 := inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + u)
    have hd : (2 : ℝ) - s * 2 ≠ 0 := by linarith
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.card_fin, Nat.cast_ofNat]
    apply (div_eq_div_iff (pow_ne_zero _ hd) (by norm_num : (4 : ℝ) ≠ 0)).2
    ring
  exact (score 1 (by norm_num)).le.trans (score t ht).symm.le

private theorem cis_residual : residualMatrix (cisDesign (1 : Design) cis) = diagonal ![0, 1] := by
  let C := cisDesign (1 : Design) cis
  have h : Cᵀ * C = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [cis, Finset.mem_singleton] at hi hj
    subst i
    subst j
    norm_num [C, cisDesign, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  change residualMatrix C = _
  rw [residualMatrix, olsMatrix_eq, h, inv_one, Matrix.one_mul]
  have hmarker : (Finset.univ : Finset ↥cis) = {⟨0, by decide⟩} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [C, cisDesign, Matrix.mul_apply,
    hmarker, Matrix.one_apply, diagonal_apply]

private theorem example_loss (b : Regulator → ℝ) :
    objective (1 : Design) expression 0 cis (fun _ => 1) 2
      (adaptiveWeights 0 (fun _ => Units.mk0 (2 : ℝ) (by norm_num)) 1) b =
      (3 - b regulator) ^ 2 / 2 + |b regulator| := by
  have hu : (Finset.univ : Finset Regulator) = {regulator} := by decide
  have hone : ∀ j : Regulator, j = regulator := by decide
  have hZ : fittedRegulators (1 : Design) expression 0 (fun _ => 1) =
      Matrix.of fun i _ => ![2, 1] i := by
    ext i j
    rw [hone j]
    have hc := congrFun (fittedRegulators_col (1 : Design) expression 0 (fun _ => 1) regulator) i
    rw [scalar_smoother (by norm_num : (0 : ℝ) < 1), smul_mulVec, one_mulVec] at hc
    fin_cases i <;> norm_num [expression, regulator] at hc ⊢ <;> exact hc
  unfold objective
  rw [cis_residual, hZ]
  norm_num [WeightedLasso.loss, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    diagonal_apply, hu, adaptiveWeights, Real.rpow_neg_one, expression, regulator]

-- The non-target expression (4,2) fits to (2,1) at t=1. Removing the first coordinate
-- leaves target 3 and predictor 1. The multiplier 2 and pilot 2 give effective penalty 1:
-- the exact coefficient is 2 rather than the unpenalized 3.
example : (fun _ : Regulator => (2 : ℝ)) ∈ gcvAdaptiveEstimates (1 : Design) expression 0 cis
    (fun _ => Units.mk0 (2 : ℝ) (by norm_num)) ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ := by
  refine ⟨fun _ => 1, fun j => one_mem_gcv (fun i => expression i j), ?_⟩
  apply isMinOn_iff.mpr
  intro b _
  rw [example_loss, example_loss]
  norm_num
  nlinarith [le_abs_self (b regulator), sq_nonneg (b regulator - 2)]
