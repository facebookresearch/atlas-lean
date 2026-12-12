/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.DoubleCentering
public import MathlibExt.LinearAlgebra.Matrix.GeneralizedMatrixDecomposition

/-!
# Tests for generalized matrix decomposition

The two weighted examples distinguish the sample and variable metrics. The singular example
separates minimizing the objective from solving both unweighted vector equations.
-/

@[expose] public section

noncomputable section

namespace Matrix.GeneralizedMatrixDecomposition.Tests

open WantedExt.Biology.GeneralizedMatrixDecompositionWanted
open EckartYoungFrobenius
open scoped MatrixOrder

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev data : Mat := !![0, 1; 2, 0]
private abbrev sampleMetric : Mat := diagonal ![4, 1]
private abbrev variableMetric : Mat := diagonal ![1, 9]
private abbrev left : Mat := diagonal ![1 / 2, 1]
private abbrev right : Mat := !![0, 1; 1 / 3, 0]
private abbrev values : Fin 2 → ℝ := ![6, 2]

private theorem sample_pd : sampleMetric.PosDef :=
  PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

private theorem variable_pd : variableMetric.PosDef :=
  PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

private theorem feasible : IsGMDFeasible sampleMetric variableMetric left values right := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [left, sampleMetric, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [right, variableMetric, Matrix.mul_apply, Fin.sum_univ_two,
        diagonal_apply, one_apply]
  · intro k; fin_cases k <;> norm_num [values]

private theorem data_dual : data * variableMetric * right = left * diagonal values ∧
    right * diagonal values = dataᵀ * sampleMetric * left := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [data, variableMetric, right, left, values, sampleMetric, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

example : data * variableMetric * dataᵀ * sampleMetric * left = left * diagonal values ^ 2 :=
  by
    calc
      _ = (data * variableMetric) * (dataᵀ * sampleMetric * left) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← data_dual.2, ← Matrix.mul_assoc, data_dual.1, Matrix.mul_assoc, pow_two]

example : weightedFrobSq sampleMetric variableMetric data = 40 := by
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

example : frobSq (CFC.sqrt sampleMetric * data * CFC.sqrt variableMetric) = 40 := by
  rw [← weightedFrobSq_eq_frobSq_sqrt sample_pd.posSemidef variable_pd.posSemidef]
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

example : weightedFrobSq 1 1 data = 5 := by
  norm_num [weightedFrobSq, data, trace, diag, Matrix.mul_apply, Fin.sum_univ_two,
    vecMul, dotProduct, vecHead, vecTail, Function.swap]

example : weightedFrobSq sampleMetric variableMetric (data - left * diagonal values * rightᵀ) =
    weightedFrobSq sampleMetric variableMetric data -
      2 * ∑ k, values k * (leftᵀ * sampleMetric * data * variableMetric * right) k k +
      ∑ k, values k ^ 2 :=
  by
    norm_num [weightedFrobSq, data, left, right, sampleMetric, variableMetric, values, trace, diag,
      Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, vecMul, dotProduct]

example : (data * variableMetric * dataᵀ * sampleMetric).trace =
    (dataᵀ * sampleMetric * data * variableMetric).trace := by
  rw [Matrix.mul_assoc (data * variableMetric), trace_mul_comm, ← Matrix.mul_assoc]

example : (36 : ℝ) ∈ spectrum ℝ (data * variableMetric * dataᵀ * sampleMetric) ↔
    (36 : ℝ) ∈ spectrum ℝ (dataᵀ * sampleMetric * data * variableMetric) :=
  mem_spectrum_kernel_cycle (by norm_num) ..

private abbrev centered : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 0; 0, 1; 1, -1]

example : sqEuclideanDistMatrix centered = !![0, 2, 5; 2, 0, 5; 5, 5, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sqEuclideanDistMatrix, centered, Fin.sum_univ_two]

example : (-(1 / 2 : ℝ)) • (Matrix.centering (Fin 3) * sqEuclideanDistMatrix centered *
    Matrix.centering (Fin 3)) = centered * centeredᵀ := by
  apply double_center_sqEuclideanDist_of_centered
  intro k; fin_cases k <;> norm_num [centered, Fin.sum_univ_succ]

example : (-(1 / 2 : ℝ)) • (Matrix.centering (Fin 2) * sqEuclideanDistMatrix data *
    Matrix.centering (Fin 2)) =
    (Matrix.centering (Fin 2) * data) * (Matrix.centering (Fin 2) * data)ᵀ :=
  double_center_sqEuclideanDist data

example : let X : Matrix (Fin 0) (Fin 2) ℝ := 0
    (-(1 / 2 : ℝ)) • (Matrix.centering (Fin 0) * sqEuclideanDistMatrix X *
      Matrix.centering (Fin 0)) = X * Xᵀ :=
  double_center_sqEuclideanDist_of_centered (fun _ ↦ by simp)

private abbrev covData : Mat := !![0, 2; 1, 0]
private abbrev loadings : Mat := !![0, 1; 1, 0]
private abbrev covValues : Fin 2 → ℝ := ![4, 1]

private theorem cov_feasible : IsGMDFeasible sampleMetric 1 left covValues loadings := by
  refine ⟨feasible.1, ?_, ?_⟩
  · rw [Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [loadings, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
  · intro k; fin_cases k <;> norm_num [covValues]

private theorem cov_dual : covData * (1 : Mat) * loadings = left * diagonal covValues := by
  rw [Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [covData, loadings, left, covValues, Matrix.mul_apply, Fin.sum_univ_two,
      diagonal_apply]

private theorem cov_energy : weightedFrobSq sampleMetric 1 covData = 17 := by
  norm_num [weightedFrobSq, sampleMetric, covData, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct, vecHead, vecTail, Function.swap]

private theorem cov_residual : weightedFrobSq sampleMetric 1
    (covData - left * diagonal covValues * loadingsᵀ) = 0 := by
  rw [residual_eq_sub_component_energy sample_pd.isHermitian isHermitian_one cov_feasible cov_dual,
    cov_energy]
  norm_num [Fin.sum_univ_two, covValues]

private theorem cov_solution :
    IsGMDSolution sampleMetric 1 covData left covValues loadings := by
  refine ⟨cov_feasible, fun U S V _ ↦ ?_⟩
  rw [cov_residual, weightedFrobSq_eq_frobSq_sqrt sample_pd.posSemidef PosSemidef.one,
    frobSq_eq_norm_sq]
  exact sq_nonneg _

private theorem cov_antitone : Antitone covValues := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [covValues] at *

example : ∀ k, covValues k = singularSeq (whiten sampleMetric 1 covData) k :=
  cov_solution.ordered_values sample_pd.posSemidef cov_antitone

example : IsGMDSolution sampleMetric 1 covData
    (left.submatrix id (Fin.castLE (le_refl 2)))
    (fun k : Fin 2 ↦ covValues (Fin.castLE (le_refl 2) k))
    (loadings.submatrix id (Fin.castLE (le_refl 2))) :=
  cov_solution.prefix_two sample_pd.posSemidef cov_antitone (le_refl 2)

example {n p : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {U : Matrix (Fin n) (Fin 3) ℝ} {V : Matrix (Fin p) (Fin 3) ℝ} {S : Fin 3 → ℝ}
    (hH : H.PosSemidef) (hs : IsGMDSolution H 1 X U S V) (hS : Antitone S) :
    IsGMDSolution H 1 X (U.submatrix id (Fin.castLE (by decide : 2 ≤ 3)))
      (fun k : Fin 2 ↦ S (Fin.castLE (by decide : 2 ≤ 3) k))
      (V.submatrix id (Fin.castLE (by decide : 2 ≤ 3))) :=
  hs.prefix_two hH hS (by decide)

example : weightedFrobSq sampleMetric 1 covData =
    weightedFrobSq sampleMetric 1
      (covData - left * diagonal covValues * loadingsᵀ) + ∑ k, covValues k ^ 2 := by
  simpa using cov_solution.prefix_two_energy sample_pd.posSemidef cov_antitone (le_refl 2)

example : biplotProjection loadings 0 1 ![3, 5] = (5, 3) := by
  norm_num [biplotProjection, loadings, Fin.sum_univ_two]

example : biplotSampleCoords loadings ![3, 5] = ![5, 3] := by
  funext k; fin_cases k <;> norm_num [biplotSampleCoords, Matrix.mulVec, loadings, dotProduct,
    Fin.sum_univ_two]

example : biplotVarCoords loadings 0 = ![0, 1] := by
  funext k; fin_cases k <;> norm_num [biplotVarCoords, biplotSampleCoords, mulVec_single, loadings]

example : explainedFraction covValues (by decide : 1 ≤ 2) (weightedFrobSq sampleMetric 1 covData) =
    16 / 17 := by norm_num [explainedFraction, covValues, cov_energy, Fin.sum_univ_succ]

example : explainedFraction covValues (le_refl 2) (weightedFrobSq sampleMetric 1 covData) ∈
    Set.Icc 0 1 :=
  by norm_num [explainedFraction, covValues, cov_energy, Fin.sum_univ_two]

example : weightedFrobSq sampleMetric 1 covData = ∑ k, covValues k ^ 2 :=
  by norm_num [cov_energy, covValues, Fin.sum_univ_two]

example : (∑ k, covValues k ^ 2) = ∑ j, ∑ k, loadings j k ^ 2 * covValues k ^ 2 :=
  by norm_num [covValues, loadings, Fin.sum_univ_two]

example : variableShare loadings covValues (weightedFrobSq sampleMetric 1 covData) =
    ![1 / 17, 16 / 17] := by
  funext j; fin_cases j <;> norm_num [variableShare, loadings, covValues, cov_energy,
    Fin.sum_univ_two]

example : ∑ j, variableShare loadings covValues (weightedFrobSq sampleMetric 1 covData) j = 1 :=
  (variableShares_partition sample_pd.posSemidef cov_feasible cov_residual
    (cov_energy ▸ by norm_num)).2

private abbrev proj : Mat := diagonal ![1, 0]
private abbrev axis : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private abbrev shifted : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

private theorem proj_psd : proj.PosSemidef :=
  posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)

private theorem proj_sq : proj * proj = proj := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [proj, diagonal_mul_diagonal, diagonal_apply]

private theorem proj_rank : (whiten proj 1 (1 : Mat)).rank = 1 := by
  rw [whiten, CFC.sqrt_one, Matrix.mul_one, Matrix.mul_one, CFC.sqrt_unique proj_sq proj_psd.nonneg,
    rank_diagonal, Fintype.card_subtype, Finset.univ_fin2]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

private abbrev oneRank : 1 ≤ (whiten proj 1 (1 : Mat)).rank := proj_rank.ge

example : IsGMDSolution proj 1 (1 : Mat) (canonicalLeft proj 1 1 oneRank)
    (fun k : Fin 1 ↦ singularSeq (whiten proj 1 (1 : Mat)) k) (canonicalRight proj 1 1 oneRank) :=
  canonical_solution proj_psd PosSemidef.one oneRank

example : let U := canonicalLeft proj 1 (1 : Mat) oneRank
          let V := canonicalRight proj 1 (1 : Mat) oneRank
          let D := diagonal (fun k : Fin 1 ↦ singularSeq (whiten proj 1 (1 : Mat)) k)
          V = U * D ∧ V * D = proj * U ∧ proj * U = U * D ^ 2 := by
  simpa using canonical_duality proj_psd PosSemidef.one oneRank

example : let U := canonicalLeft proj 1 (1 : Mat) oneRank
          let V := canonicalRight proj 1 (1 : Mat) oneRank
          let S := (fun k : Fin 1 ↦ singularSeq (whiten proj 1 (1 : Mat)) k)
          weightedFrobSq proj 1 (1 - U * diagonal S * Vᵀ) = 0 := by
  have hz : weightedFrobSq proj 1 (1 - proj) = 0 := by
    norm_num [weightedFrobSq, proj, trace, diag, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two,
      vecHead, vecTail, Function.swap]
  have hp : whiten proj 1 (1 : Mat) = proj := by
    simp [whiten, CFC.sqrt_one, CFC.sqrt_unique proj_sq proj_psd.nonneg]
  have hb := (canonical_optimal proj_psd PosSemidef.one oneRank).2 proj (hp ▸ proj_rank.le)
  rw [hz] at hb
  refine le_antisymm hb ?_
  rw [weightedFrobSq_eq_frobSq_sqrt proj_psd PosSemidef.one, frobSq_eq_norm_sq]
  exact sq_nonneg _

/-- With `X = (1,−1)ᵀ`, `H = diag(1,0)`, `R = V = S = 1` and `U = (1,0)ᵀ`, the column of
`X` sums to zero. This feasible minimizer has squared residual zero, no larger than that of any
matrix, and satisfies `V S = Xᵀ H U` but not `X Xᵀ H U = U S²`. -/
theorem singular_minimizer_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let H := diagonal ![(1 : ℝ), 0]
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Fin 1 → ℝ := fun _ ↦ 1
    (∀ k, ∑ i, X i k = 0) ∧ IsGMDSolution H 1 X U S V ∧
      weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = 0 ∧
      (∀ M, weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) ≤ weightedFrobSq H 1 (X - M)) ∧
      V * diagonal S = Xᵀ * H * U ∧
      X * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Xᵀ * H * U ≠ U * diagonal S ^ 2 := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  have hf : IsGMDFeasible proj 1 axis (fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine ⟨?_, by simp, fun _ ↦ zero_le_one⟩
    ext i j; fin_cases i; fin_cases j
    norm_num [proj, axis, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hz : weightedFrobSq proj 1 (X - axis) = 0 := by
    norm_num [weightedFrobSq, X, proj, axis, trace, diag, Matrix.mul_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.sum_univ_succ, vecMul, dotProduct]
  have hfit : axis * diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ =
      axis := by rw [diagonal_one, transpose_one, Matrix.mul_one, Matrix.mul_one]
  refine ⟨?_, ⟨hf, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k; norm_num [Fin.sum_univ_two]
  · intro U' S' V' _
    rw [hfit, hz]
    rw [weightedFrobSq_eq_frobSq_sqrt proj_psd PosSemidef.one, frobSq_eq_norm_sq]
    exact sq_nonneg _
  · rw [hfit]; exact hz
  · intro M
    rw [hfit, hz]
    rw [weightedFrobSq_eq_frobSq_sqrt proj_psd PosSemidef.one, frobSq_eq_norm_sq]
    exact sq_nonneg _
  · ext i j; fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_succ,
      vecMul, dotProduct]
  · intro he
    have hx := congrArg (fun B : Matrix (Fin 2) (Fin 1) ℝ ↦ B 1 0) he
    norm_num [Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_succ,
      vecMul, dotProduct, vecHead, vecTail, Function.swap] at hx

-- The failed eigenvector equation in this example does not invalidate weighted duality.
example : let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    proj * (X * (1 : Matrix (Fin 1) (Fin 1) ℝ)) = proj * axis := by
  have h := singular_minimizer_counterexample.2.1.weighted_duality proj_psd PosSemidef.one
  simpa using h.1

private theorem data_rank : data.rank = 2 := by
  apply (rank_of_isUnit data _).trans (Fintype.card_fin 2)
  apply (Matrix.isUnit_iff_isUnit_det data).mpr
  norm_num [data, det_fin_two]

private theorem weighted_rank : (whiten sampleMetric variableMetric data).rank = 2 :=
  (rank_whiten_of_posDef sample_pd variable_pd data).trans data_rank

private theorem data_residual :
    weightedFrobSq sampleMetric variableMetric (data - left * diagonal values * rightᵀ) = 0 := by
  rw [residual_eq_sub_component_energy sample_pd.isHermitian variable_pd.isHermitian feasible
    data_dual.1]
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct, values]

-- The duality theorem takes a minimizer, not a particular SVD construction.
private theorem data_solution :
    IsGMDSolution sampleMetric variableMetric data left values right := by
  refine ⟨feasible, fun U' S' V' _ ↦ ?_⟩
  rw [data_residual, weightedFrobSq_eq_frobSq_sqrt sample_pd.posSemidef variable_pd.posSemidef,
    frobSq_eq_norm_sq]
  exact sq_nonneg _

example : data * variableMetric * right = left * diagonal values ∧
    right * diagonal values = dataᵀ * sampleMetric * left ∧
    data * variableMetric * dataᵀ * sampleMetric * left = left * diagonal values ^ 2 :=
  data_solution.duality sample_pd variable_pd

example : ¬ IsGMDSolution sampleMetric variableMetric data left (fun _ ↦ 0) right := by
  intro h
  have hb := h.2 left values right feasible
  rw [data_residual] at hb
  norm_num [weightedFrobSq, sampleMetric, variableMetric, data, trace, diag, Matrix.mul_apply,
    Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct] at hb

private theorem trunc_rank : 1 ≤ (whiten sampleMetric variableMetric data).rank := by
  rw [weighted_rank]; decide

-- A genuine truncation: one positive component retained, one discarded.
example : let A := whiten sampleMetric variableMetric data
          let h : 1 ≤ A.rank := trunc_rank
          let Y := canonicalLeft sampleMetric variableMetric data h *
            diagonal (fun k : Fin 1 ↦ singularSeq A k) *
            (canonicalRight sampleMetric variableMetric data h)ᵀ
          weightedFrobSq sampleMetric variableMetric (data - Y) = singularTailSq A 1 ∧
            ∀ M : Mat, M.rank ≤ 1 → weightedFrobSq sampleMetric variableMetric (data - Y) ≤
              weightedFrobSq sampleMetric variableMetric (data - M) :=
  canonical_optimal sample_pd.posSemidef variable_pd.posSemidef (trunc_rank)

example : ∃ (U V : Matrix (Fin 2) (Fin 1) ℝ) (s : Fin 1 → ℝ),
    IsGMDSolution sampleMetric variableMetric data U s V ∧ 0 < s 0 ∧
    data * variableMetric * dataᵀ * sampleMetric * U = U * diagonal s ^ 2 := by
  obtain ⟨U, s, V, hf, hs, _, _, _, he, _⟩ := exists_gmd sample_pd.posSemidef
    variable_pd.posSemidef (X := data) (q := 1) (trunc_rank)
  exact ⟨U, V, s, hf, hs 0, he⟩

example : ∃ (U : Matrix (Fin 2) (Fin 1) ℝ) (s : Fin 1 → ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
    IsGMDSolution 1 1 data U s V ∧ s = (fun k : Fin 1 ↦ singularSeq data k) ∧ (∀ k, 0 < s k) ∧
    Antitone s ∧
    U * diagonal s * Vᵀ = truncSVD data 1 ∧
    weightedFrobSq 1 1 (data - U * diagonal s * Vᵀ) = singularTailSq data 1 :=
  identity_gmd data (by rw [data_rank]; decide)

example : (shifted * diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) * axisᵀ).rank ≤ 1 :=
  (rank_mul_le_left _ axisᵀ).trans (by simpa using
    (shifted * diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).rank_le_card_width)

-- The alternative left representative differs from the eigenvector by an actual kernel vector.
example : shifted ≠ axis ∧ proj * (shifted - axis) = 0 ∧ proj * axis = axis := by
  refine ⟨fun he ↦ ?_, ?_, ?_⟩
  · have hx := congrArg (fun B : Matrix (Fin 2) (Fin 1) ℝ ↦ B 1 0) he
    norm_num [shifted, axis] at hx
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [proj, shifted, axis, diagonal_mul]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [proj, axis, diagonal_mul]

example : explainedFraction covValues (le_refl 2) (weightedFrobSq sampleMetric 1 covData) = 1 := by
  norm_num [explainedFraction, covValues, cov_energy, Fin.sum_univ_two]

example : explainedFraction (fun k : Fin 2 ↦ singularSeq (whiten sampleMetric 1 covData) k)
    (le_refl 2) (weightedFrobSq sampleMetric 1 covData) ∈ Set.Icc 0 1 := by
  apply canonical_explainedFraction sample_pd.posSemidef _ _ (cov_energy ▸ by norm_num)
  rw [rank_whiten_of_posDef sample_pd PosDef.one, rank_of_isUnit covData]
  · decide
  · apply (Matrix.isUnit_iff_isUnit_det covData).mpr
    norm_num [covData, det_fin_two]

example : biplotVarCoords loadings 1 0 = 1 := by
  norm_num [biplotVarCoords, biplotSampleCoords, mulVec_single, loadings]

-- With both metrics and the transformed data zero the construction still admits zero components.
example : ∃ (U V : Matrix (Fin 2) (Fin 0) ℝ) (S : Fin 0 → ℝ),
    IsGMDSolution (0 : Mat) 0 data U S V ∧ weightedFrobSq 0 0 (data - U * diagonal S * Vᵀ) = 0 := by
  obtain ⟨U, S, V, hf, _⟩ := exists_gmd (X := data) (H := (0 : Mat)) (R := (0 : Mat))
    PosSemidef.zero PosSemidef.zero (Nat.zero_le _)
  exact ⟨U, V, S, hf, by simp [weightedFrobSq]⟩

private abbrev nullData : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; -1]
private abbrev nullMetric : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 0, 0]

private theorem nullMetric_psd : nullMetric.PosSemidef :=
  posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)

private theorem nullMetric_rank : nullMetric.rank = 1 := by
  rw [rank_diagonal, Fintype.card_subtype,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

private theorem whiten_nullData : whiten nullMetric 1 nullData = 0 := by
  have hid : nullMetric * nullMetric = nullMetric := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [nullMetric, diagonal_mul_diagonal, diagonal_apply]
  rw [whiten, CFC.sqrt_unique hid nullMetric_psd.nonneg, CFC.sqrt_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [nullMetric, nullData, diagonal_mul]

example : explainedFraction covValues (le_refl 2) 0 = 0 ∧
    variableShare loadings covValues 0 0 = 0 := by
  simp [explainedFraction, variableShare]

-- The positive-component theorem cannot supply this one-column global minimizer: effective
-- rank is zero despite the rank-one metric. The data are nonzero and column-centered.
example : (∀ k, ∑ i, nullData i k = 0) ∧ nullData ≠ 0 ∧ (whiten nullMetric 1 nullData).rank = 0 ∧
    ∃ (U : Matrix (Fin 3) (Fin 1) ℝ) (S : Fin 1 → ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ),
      IsGMDSolution nullMetric 1 nullData U S V ∧ S = 0 ∧
      weightedFrobSq nullMetric 1 (nullData - U * diagonal S * Vᵀ) = 0 ∧
      ∀ M, M.rank ≤ 1 → weightedFrobSq nullMetric 1 (nullData - U * diagonal S * Vᵀ) ≤
        weightedFrobSq nullMetric 1 (nullData - M) := by
  have hr : (whiten nullMetric 1 nullData).rank = 0 := by rw [whiten_nullData, rank_zero]
  refine ⟨?_, ?_, hr, ?_⟩
  · intro k; fin_cases k; norm_num [nullData, Fin.sum_univ_succ]
  · intro he
    have hx := congrArg (fun B : Matrix (Fin 3) (Fin 1) ℝ ↦ B 1 0) he
    norm_num [nullData] at hx
  obtain ⟨U, S, V, hf, _, hs, he, hm⟩ := exists_gmd_of_le_rank nullMetric_psd PosSemidef.one
    nullMetric_rank.ge (by simp [rank_one]) nullData
  refine ⟨U, S, V, hf, ?_, ?_, hm⟩
  · rw [hs, whiten_nullData]; funext k
    simp [singularSeq]
  · rw [he, singularTailSq_eq_sum_Ico]; simp

-- A mixed completion retains a genuinely positive component and pads just the second column.
open scoped Matrix.Norms.Frobenius in
example : ∃ (U V : Mat) (S : Fin 2 → ℝ), IsGMDSolution 1 1 proj U S V ∧
    0 < S 0 ∧ S 1 = 0 ∧ proj * V = U * diagonal S ∧ proj = U * diagonal S * Vᵀ := by
  have hw : whiten 1 1 proj = proj := by simp [whiten, CFC.sqrt_one]
  have hr : Module.finrank ℝ (toEuclideanLin proj).range = 1 := by
    have hp : whiten proj 1 (1 : Mat) = proj := by
      simp [whiten, CFC.sqrt_one, CFC.sqrt_unique proj_sq proj_psd.nonneg]
    rw [toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin, ← hp]
    exact proj_rank
  obtain ⟨U, S, V, hf, _, hs, _, hm⟩ := exists_gmd_of_le_rank (H := (1 : Mat)) (R := (1 : Mat))
    (q := 2) PosSemidef.one PosSemidef.one (by simp [rank_one]) (by simp [rank_one]) proj
  rw [hw] at hs
  refine ⟨U, V, S, hf, ?_, ?_, by simpa using (hf.duality PosDef.one PosDef.one).1, ?_⟩
  · rw [hs]; apply (toEuclideanLin proj).singularValues_pos_iff_lt_finrank_range.mpr
    rw [hr]; decide
  · rw [hs]; apply (toEuclideanLin proj).singularValues_eq_zero_iff_le_finrank_range.mpr
    rw [hr]; decide
  · have hb := hm proj (by simpa using proj.rank_le_card_width)
    rw [sub_self, weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one,
      weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one] at hb
    simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, frobSq_eq_norm_sq, norm_zero,
      zero_pow (by decide : 2 ≠ 0)] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm hb (sq_nonneg _))))

-- Centered data, both kernels singular, q = 1. Every minimizer violates Proposition 1(b).
private abbrev hiddenData : Mat := !![0, 1; 0, -1]

example : (∀ j, ∑ i, hiddenData i j = 0) ∧
    (∃ (U V : Matrix (Fin 2) (Fin 1) ℝ) (S : Fin 1 → ℝ),
      IsGMDSolution proj proj hiddenData U S V) ∧
    ∀ (U V : Matrix (Fin 2) (Fin 1) ℝ) (S : Fin 1 → ℝ),
      IsGMDSolution proj proj hiddenData U S V →
      S = 0 ∧ V * diagonal S ≠ hiddenDataᵀ * proj * U := by
  have hp : 1 ≤ proj.rank := by
    have he : whiten proj 1 (1 : Mat) = proj := by
      simp [whiten, CFC.sqrt_one, CFC.sqrt_unique proj_sq proj_psd.nonneg]
    exact he ▸ proj_rank.ge
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [hiddenData, Fin.sum_univ_two]
  · obtain ⟨U, S, V, hs, _⟩ := exists_gmd_of_le_rank proj_psd proj_psd hp hp hiddenData
    exact ⟨U, V, S, hs⟩
  · intro U V S hs
    have hU := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hs.1.1
    have hu : U 0 0 ≠ 0 := by
      intro hz
      norm_num [proj, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, hz] at hU
    have hl := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0)
      (hs.weighted_duality proj_psd proj_psd).1
    have hzero : S = 0 := by
      funext k; fin_cases k
      have hh : U 0 0 * S 0 = 0 := by
        simpa [proj, hiddenData, mul_diagonal, diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two,
          vecMul, dotProduct, diagonal_apply] using hl.symm
      exact (mul_eq_zero.mp hh).resolve_left hu
    refine ⟨hzero, fun h ↦ hu ?_⟩
    have hr := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 1 0) h
    simpa [hzero, proj, hiddenData, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
      using hr.symm

private abbrev unordered : Fin 2 → ℝ := ![1, 2]
private abbrev diagData : Mat := diagonal unordered

-- A one-column approximation leaves error 1, while the total squared energy is 5.
private theorem diagData_gap : singularSeq diagData 1 < singularSeq diagData 0 := by
  have htot := frobenius_sub_truncSVD_sq diagData 0
  have hzero : truncSVD diagData 0 = 0 := by simp [truncSVD]
  rw [hzero, sub_zero, ← frobSq_eq_norm_sq,
    show Finset.Ico 0 2 = {0, 1} by decide] at htot
  let B : Mat := diagonal ![0, 2]
  have hr : B.rank ≤ 1 := by
    dsimp only [B]
    rw [rank_diagonal, Fintype.card_subtype, Finset.univ_fin2]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  have htail := singularTailSq_le_frobSq_sub diagData B hr
  rw [singularTailSq_eq_sum_Ico, show Finset.Ico 1 2 = {1} by decide] at htail
  norm_num [frobSq, diagData, B, unordered, Fin.sum_univ_two, diagonal_apply] at htot htail
  change 5 = singularSeq diagData 0 ^ 2 + singularSeq diagData 1 ^ 2 at htot
  have hb : singularSeq diagData 1 ≤ 1 := (abs_le.mp htail).2
  by_contra! hn
  have h₀ := mul_self_le_mul_self ((toEuclideanLin diagData).singularValues_nonneg 0) (hn.trans hb)
  have h₁ := mul_self_le_mul_self ((toEuclideanLin diagData).singularValues_nonneg 1) hb
  change singularSeq diagData 0 * singularSeq diagData 0 ≤ 1 * 1 at h₀
  change singularSeq diagData 1 * singularSeq diagData 1 ≤ 1 * 1 at h₁
  linarith only [htot, h₀, h₁]

private theorem diagData_rank : diagData.rank = 2 := by
  apply (rank_of_isUnit diagData _).trans (Fintype.card_fin 2)
  apply (isUnit_iff_isUnit_det _).mpr
  norm_num [diagData, unordered, det_fin_two, diagonal_apply]

private theorem diagData_simple :
    Function.Injective (fun j : Fin (whiten (1 : Mat) 1 diagData).rank ↦
      singularSeq (whiten (1 : Mat) 1 diagData) j) := by
  have hw : whiten (1 : Mat) 1 diagData = diagData := by simp [whiten, CFC.sqrt_one]
  rw [hw]
  intro j k he
  apply Fin.ext
  have hj : j.val < 2 := j.isLt.trans_le diagData_rank.le
  have hk : k.val < 2 := k.isLt.trans_le diagData_rank.le
  by_contra hn
  rcases (show j.val = 0 ∧ k.val = 1 ∨ j.val = 1 ∧ k.val = 0 by omega) with h | h
  · exact diagData_gap.ne' (by simpa only [h.1, h.2] using he)
  · exact diagData_gap.ne (by simpa only [h.1, h.2] using he)

private theorem ascending_solution : IsGMDSolution (1 : Mat) 1 diagData (-1) unordered (-1) := by
  refine ⟨⟨by simp, by simp, fun j ↦ ?_⟩, ?_⟩
  · fin_cases j <;> norm_num [unordered]
  · intro U S V _
    have hfit : (-1 : Mat) * diagonal unordered * (-1 : Mat)ᵀ = diagData := by simp [diagData]
    have hz : weightedFrobSq (1 : Mat) 1 (0 : Mat) = 0 := by simp [weightedFrobSq]
    rw [hfit, sub_self, hz, weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one,
      frobSq_eq_norm_sq]
    exact sq_nonneg _

-- The leading value is in slot 1, not slot 0, of this exact, ascending-order minimizer.
-- The sign obtained for its left column must work for its right column as well.
example : let h : 2 ≤ (whiten (1 : Mat) 1 diagData).rank := by
            rw [rank_whiten_of_posDef PosDef.one PosDef.one, diagData_rank]
          ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
            (-1 : Mat).col 1 = e • (canonicalLeft 1 1 diagData h).col 0 ∧
            (-1 : Mat).col 1 = e • (canonicalRight 1 1 diagData h).col 0 := by
  intro h
  obtain ⟨π, ε, hπε⟩ := ascending_solution.exists_signed_permutation PosDef.one PosDef.one
    diagData_rank.ge diagData_simple
  have hlt : unordered (π 1) < unordered (π 0) := by
    rw [(hπε 1).2.1, (hπε 0).2.1]
    simpa [whiten, CFC.sqrt_one] using diagData_gap
  have hslot : π 0 = 1 := by
    have hz : π 0 ≠ 0 := by
      intro he
      rw [he] at hlt
      generalize π 1 = k at hlt
      fin_cases k <;> norm_num [unordered] at hlt
    generalize π 0 = k at hz ⊢
    fin_cases k <;> simp_all
  exact ⟨ε 0, (hπε 0).1, by simpa only [hslot] using (hπε 0).2.2⟩

-- With one of two positive components retained, both columns use the same leading index and sign.
example {U V : Matrix (Fin 2) (Fin 1) ℝ} {S : Fin 1 → ℝ}
    (h : IsGMDSolution (1 : Mat) 1 diagData U S V) :
    let hq : 1 ≤ (whiten (1 : Mat) 1 diagData).rank := by
      rw [rank_whiten_of_posDef PosDef.one PosDef.one, diagData_rank]; decide
    S 0 = singularSeq diagData 0 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      U.col 0 = e • (canonicalLeft 1 1 diagData hq).col 0 ∧
      V.col 0 = e • (canonicalRight 1 1 diagData hq).col 0 := by
  intro hq
  have hq' : 1 ≤ diagData.rank := by rw [diagData_rank]; decide
  obtain ⟨π, ε, hπε⟩ := h.exists_signed_permutation PosDef.one PosDef.one hq' diagData_simple
  have hi : π 0 = 0 := Subsingleton.elim _ _
  obtain ⟨he, hv, hU, hV⟩ := hπε 0
  rw [hi] at hU hV
  exact ⟨by simpa [hi, whiten, CFC.sqrt_one] using hv, ε 0, he, hU, hV⟩

end Matrix.GeneralizedMatrixDecomposition.Tests
