/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SuccessorSingularFeatures
import Mathlib.Tactic

/-!
# Tests for the best features of the values of rewards with identity second moments

* `rademacher_cov`: the uniform law on the four points `(±1, ±1)` has identity second moments, so
  the theorem applies to it.
* The chain `toFirst` on two states always moves to the first state; it is not symmetric. With the
  discount `1 / 4` its successor matrix is `psiFirst` (`successorMatrix_toFirst`), with squared
  singular values `2` and `8 / 9` (`sq_singularValues_toFirst`). The leading right direction `(3,
  1)`, an eigenvector of `Ψᵀ Ψ` for `2`, is mapped onto a multiple of `(2, 1)` (`psiFirst_mulVec`).
  The feature `(2, 1)` has the least error `8 / 9` (`featureError_two_one`), and the feature `(3,
  1)` the error `41 / 45` (`featureError_three_one`). With three features built from the two right
  singular vectors by zero padding, the third column is zero and the error is `0`
  (`featureError_three_features`).
* On two states, the process `half` moves to a uniformly chosen state. It is symmetric, its
  eigenvalues are `1` and `0` (`orderedEigenvalues_half`), and its first eigenvector is constant
  (`first_feature_const`). With the discount `1 / 2`, the singular values of the successor matrix
  are `2` and `1` (`singularValues_half`), and one feature leaves an error of at least `1`, attained
  by the constant feature (`one_feature_half`).
-/

open Finset Matrix MeasureTheory Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.SuccessorSingularFeatures
  MathlibExt.Probability.Statistics.PCA

namespace CSLibExtTest.Algorithms.Lean.MDP.SuccessorSingularFeatures

/-! ### A law with identity second moments -/

-- The uniform law on the four points `(±1, ±1)`.
noncomputable def rademacher : Measure (Fin 2 → ℝ) :=
  (1 / 4 : ENNReal) • (Measure.dirac ![1, 1] + Measure.dirac ![1, -1] + Measure.dirac ![-1, 1] +
    Measure.dirac ![-1, -1])

private theorem integrable_dirac' (f : (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ) :
    Integrable f (Measure.dirac a) :=
  memLp_one_iff_integrable.mp (memLp_dirac eNorm_lt_top)

theorem rademacher_cov :
    ∀ i j, ∫ r, r i * r j ∂rademacher = if i = j then 1 else 0 := by
  intro i j
  · have hI : ∀ a : Fin 2 → ℝ, Integrable (fun r : Fin 2 → ℝ => r i * r j) (Measure.dirac a) :=
      fun a => integrable_dirac' _ a
    unfold rademacher
    rw [integral_smul_measure, integral_add_measure (((hI _).add_measure (hI _)).add_measure
      (hI _)) (hI _), integral_add_measure ((hI _).add_measure (hI _)) (hI _),
      integral_add_measure (hI _) (hI _)]
    simp only [integral_dirac]
    fin_cases i <;> fin_cases j <;> norm_num

/-! ### A chain that is not symmetric -/

-- The chain on two states that always moves to the first state.
noncomputable def toFirst : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]

theorem toFirst_mem : toFirst ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
    simp [toFirst, Fin.sum_univ_two]

-- The successor matrix of the chain for the discount `1 / 4`.
noncomputable def psiFirst : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, 0; 1 / 3, 1]

theorem successorMatrix_toFirst :
    successorMatrix toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) =
      psiFirst := by
  rw [((successor_singular_features toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) (μ := rademacher) rademacher_cov 0).1).1]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toFirst, psiFirst, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

-- A squared singular value of the successor matrix of the chain is `2` or `8 / 9`.
theorem sq_singularValues_toFirst_mem {i : ℕ} (hi : i < 2) :
    (Matrix.toEuclideanLin psiFirst).singularValues i ^ 2 = 2 ∨
      (Matrix.toEuclideanLin psiFirst).singularValues i ^ 2 = 8 / 9 := by
  set T := Matrix.toEuclideanLin psiFirst
  set c := T.singularValues i ^ 2
  obtain ⟨v, hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (by rw [finrank_euclideanSpace_fin]; exact hi)).exists_hasEigenvector
  have heq := hv.apply_eq_smul
  have hcomp : ∀ j : Fin 2, inner ℝ (T v) (T (EuclideanSpace.single j 1)) = c * v j := by
    intro j
    have h := congrArg (fun x => inner ℝ x (EuclideanSpace.single j (1 : ℝ))) heq
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left] at h
    rw [h, real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp [c]
  have h0 := hcomp 0
  have h1 := hcomp 1
  simp only [T, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct] at h0 h1
  simp [psiFirst, dotProduct, mulVec, Fin.sum_univ_two] at h0 h1
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hcon
    apply hv.2
    ext j
    fin_cases j
    · exact not_not.mp fun h => hcon (Or.inl h)
    · exact not_not.mp fun h => hcon (Or.inr h)
  have hpoly : (c - 2) * (c - 8 / 9) = 0 := by
    rcases hne with h | h
    · have : (c - 2) * (c - 8 / 9) * v 0 = 0 := by
        linear_combination (-(c - 1)) * h0 - (1 / 3) * h1
      exact (mul_eq_zero.mp this).resolve_right h
    · have : (c - 2) * (c - 8 / 9) * v 1 = 0 := by
        linear_combination (-1 / 3) * h0 - (c - 17 / 9) * h1
      exact (mul_eq_zero.mp this).resolve_right h
  rcases mul_eq_zero.mp hpoly with h | h
  · left; linarith
  · right; linarith

-- The squared singular values of the successor matrix of the chain are `2` and `8 / 9`.
theorem sq_singularValues_toFirst :
    (Matrix.toEuclideanLin psiFirst).singularValues 0 ^ 2 = 2 ∧
      (Matrix.toEuclideanLin psiFirst).singularValues 1 ^ 2 = 8 / 9 := by
  have hsum : (Matrix.toEuclideanLin psiFirst).singularValues 0 ^ 2 +
      (Matrix.toEuclideanLin psiFirst).singularValues 1 ^ 2 = 26 / 9 := by
    have h := Matrix.EckartYoungFrobenius.frobSq_eq_sum_sq_singularSeq psiFirst
    have h2 := Matrix.EckartYoungFrobenius.singularTailSq_eq_sum_Ico psiFirst 0
    have h3 : Matrix.EckartYoungFrobenius.singularTailSq psiFirst 0 =
        (Matrix.EckartYoungFrobenius.singularSeq psiFirst).sum fun _ s => s ^ 2 := by
      simp [Matrix.EckartYoungFrobenius.singularTailSq]
    rw [← h3, h2] at h
    have h4 : Matrix.EckartYoungFrobenius.frobSq psiFirst = 26 / 9 := by
      simp [Matrix.EckartYoungFrobenius.frobSq, psiFirst, Fin.sum_univ_two]
      norm_num
    rw [h4, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa using h.symm
  have hanti := (Matrix.toEuclideanLin psiFirst).singularValues_antitone (show 0 ≤ 1 by norm_num)
  have hnn := (Matrix.toEuclideanLin psiFirst).singularValues_nonneg 1
  have hsq : (Matrix.toEuclideanLin psiFirst).singularValues 1 ^ 2 ≤
      (Matrix.toEuclideanLin psiFirst).singularValues 0 ^ 2 :=
    pow_le_pow_left₀ hnn hanti 2
  rcases sq_singularValues_toFirst_mem (i := 0) (by norm_num) with h0 | h0 <;>
    rcases sq_singularValues_toFirst_mem (i := 1) (by norm_num) with h1 | h1 <;>
    constructor <;> linarith

-- The leading right direction `(3, 1)`, an eigenvector of `Ψᵀ Ψ` for `2`, is mapped onto a
-- multiple of `(2, 1)`.
theorem psiFirst_mulVec : (psiFirstᵀ * psiFirst) *ᵥ ![3, 1] = (2 : ℝ) • ![3, 1] ∧
    psiFirst *ᵥ ![3, 1] = (2 : ℝ) • ![2, 1] := by
  constructor <;> ext i <;>
    fin_cases i <;> simp [psiFirst, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;>
    norm_num

-- The error of one feature `u` for the chain with the discount `1 / 4`.
theorem featureError_toFirst (u : Fin 2 → ℝ) :
    featureError toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
        rademacher (Matrix.of fun i (_ : Fin 1) => u i) =
      ⨅ W : Matrix (Fin 1) (Fin 2) ℝ,
        Matrix.EckartYoungFrobenius.frobSq
          (psiFirst - Matrix.of (fun i (_ : Fin 1) => u i) * W) := by
  rw [((successor_singular_features toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) rademacher_cov 1).2.1 _).1, successorMatrix_toFirst]

private theorem frobSq_one (u : Fin 2 → ℝ) (W : Matrix (Fin 1) (Fin 2) ℝ) :
    Matrix.EckartYoungFrobenius.frobSq (psiFirst - Matrix.of (fun i (_ : Fin 1) => u i) * W) =
      (4 / 3 - u 0 * W 0 0) ^ 2 + (0 - u 0 * W 0 1) ^ 2 + (1 / 3 - u 1 * W 0 0) ^ 2 +
        (1 - u 1 * W 0 1) ^ 2 := by
  simp [Matrix.EckartYoungFrobenius.frobSq, psiFirst, Fin.sum_univ_two, Matrix.mul_apply]
  ring

private theorem bdd_one (u : Fin 2 → ℝ) : BddBelow (Set.range fun W : Matrix (Fin 1) (Fin 2) ℝ =>
    Matrix.EckartYoungFrobenius.frobSq (psiFirst - Matrix.of (fun i (_ : Fin 1) => u i) * W)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

-- The feature `(2, 1)`, half the image of `(3, 1)`, has the least error `8 / 9`.
theorem featureError_two_one :
    featureError toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      rademacher (Matrix.of fun i (_ : Fin 1) => ![2, 1] i) = 8 / 9 := by
  apply le_antisymm
  · rw [featureError_toFirst]
    refine (ciInf_le (bdd_one _) !![3 / 5, 1 / 5]).trans (le_of_eq ?_)
    rw [frobSq_one]
    simp
    norm_num
  · have h := ((successor_singular_features toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) rademacher_cov 1).2.1
        (Matrix.of fun i (_ : Fin 1) => ![2, 1] i)).2
    rw [successorMatrix_toFirst, Finset.sum_Ico_eq_sum_range] at h
    simpa [sq_singularValues_toFirst.2] using h

-- The leading right direction `(3, 1)` itself is a worse feature, with the error `41 / 45`.
theorem featureError_three_one :
    featureError toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      rademacher (Matrix.of fun i (_ : Fin 1) => ![3, 1] i) = 41 / 45 := by
  rw [featureError_toFirst]
  apply le_antisymm
  · refine (ciInf_le (bdd_one _) !![13 / 30, 1 / 10]).trans (le_of_eq ?_)
    rw [frobSq_one]
    simp
    norm_num
  · refine le_ciInf fun W => ?_
    rw [frobSq_one]
    simp
    nlinarith [sq_nonneg (W 0 0 - 13 / 30), sq_nonneg (W 0 1 - 1 / 10)]

-- For the padded singular-vector construction, the extra columns are zero and the error is `0`.
theorem featureError_three_features :
    featureError toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      rademacher (firstColumns (fun i => Matrix.toEuclideanLin (successorMatrix toFirst_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))
        (Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix toFirst_mem
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)) i)) 3) = 0 ∧
      ∀ s, firstColumns (fun i => Matrix.toEuclideanLin (successorMatrix toFirst_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))
        (Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix toFirst_mem
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)) i)) 3 s 2 = 0 := by
  refine ⟨?_, fun s => by simp [firstColumns]⟩
  rw [(successor_singular_features toFirst_mem (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) rademacher_cov 3).2.2.1]
  simp

/-! ### Two states -/

-- The process on two states that moves to a uniformly chosen state.
noncomputable def half : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

theorem half_mem : half ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ => by norm_num [half], fun _ => by norm_num [half]⟩

theorem half_isHermitian : half.IsHermitian := by
  ext i j
  simp [half]

theorem orderedEigenbasis_half_ne_zero (i : Fin 2) :
    ⇑(orderedEigenbasis half_isHermitian i) ≠ 0 := by
  intro h0
  have h1 := (orderedEigenbasis half_isHermitian).orthonormal.1 i
  have : orderedEigenbasis half_isHermitian i = 0 := by
    ext s
    exact congrFun h0 s
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

-- The eigenvalues of `half` are `1` and `0`.
theorem orderedEigenvalues_half :
    orderedEigenvalues half_isHermitian 0 = 1 ∧ orderedEigenvalues half_isHermitian 1 = 0 := by
  have hsq : ∀ i, orderedEigenvalues half_isHermitian i ^ 2 =
      orderedEigenvalues half_isHermitian i := by
    intro i
    set e := ⇑(orderedEigenbasis half_isHermitian i)
    set c := orderedEigenvalues half_isHermitian i
    have h := mulVec_orderedEigenbasis half_isHermitian i
    have hhh : half * half = half := by
      ext a b
      simp [half, Matrix.mul_apply]
    have h2 : half *ᵥ (half *ᵥ e) = half *ᵥ e := by rw [mulVec_mulVec, hhh]
    rw [h, mulVec_smul, h, smul_smul] at h2
    have h3 : (c * c - c) • e = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · nlinarith
    · exact absurd h4 (orderedEigenbasis_half_ne_zero i)
  have hsum := sum_orderedEigenvalues half_isHermitian
  rw [Fin.sum_univ_two] at hsum
  have htr : half.trace = 1 := by
    simp [Matrix.trace, half]
  rw [htr] at hsum
  have hanti := orderedEigenvalues_antitone half_isHermitian (show (0 : Fin 2) ≤ 1 by decide)
  have h0 := hsq 0
  have h1 := hsq 1
  have h0' : orderedEigenvalues half_isHermitian 0 = 0 ∨
      orderedEigenvalues half_isHermitian 0 = 1 := by
    have : orderedEigenvalues half_isHermitian 0 *
        (orderedEigenvalues half_isHermitian 0 - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases h0' with h | h <;> constructor <;> nlinarith

-- The first eigenvector of `half` is constant.
theorem first_feature_const :
    orderedEigenbasis half_isHermitian 0 0 = orderedEigenbasis half_isHermitian 0 1 := by
  have h := congrFun (mulVec_orderedEigenbasis half_isHermitian 0) 0
  rw [orderedEigenvalues_half.1] at h
  simp [mulVec, dotProduct, half, Fin.sum_univ_two] at h
  linarith

-- With the discount `1 / 2`, the singular values of the successor matrix are `2` and `1`.
theorem singularValues_half :
    (Matrix.toEuclideanLin (successorMatrix half_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))).singularValues 0 = 2 ∧
      (Matrix.toEuclideanLin (successorMatrix half_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))).singularValues 1 = 1 := by
  have h := ((successor_singular_features half_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) rademacher_cov 0).2.2.2
      half_isHermitian).2.2
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one] at h0 h1
  rw [orderedEigenvalues_half.1] at h0
  rw [orderedEigenvalues_half.2] at h1
  constructor
  · rw [h0]; norm_num
  · rw [h1]; norm_num

-- With one feature the error is at least `1`, and the first eigenvector, constant, attains it.
theorem one_feature_half :
    (∀ Φ : Matrix (Fin 2) (Fin 1) ℝ, 1 ≤ featureError half_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) rademacher Φ) ∧
    featureError half_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      rademacher (firstColumns (fun i => orderedEigenbasis half_isHermitian i) 1) = 1 := by
  obtain ⟨ha, hb, -⟩ := (successor_singular_features half_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) rademacher_cov 1).2.2.2 half_isHermitian
  have htail : ∑ i : Fin 2 with 1 ≤ i.val,
      ((1 - 1 / 2 * orderedEigenvalues half_isHermitian i)⁻¹) ^ 2 = 1 := by
    rw [sum_filter, Fin.sum_univ_two]
    simp [orderedEigenvalues_half.2]
  rw [htail] at ha hb
  exact ⟨ha, hb⟩

end CSLibExtTest.Algorithms.Lean.MDP.SuccessorSingularFeatures
