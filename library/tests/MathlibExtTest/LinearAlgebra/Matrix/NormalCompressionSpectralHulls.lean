/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NormalCompressionSpectralHulls
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Examples of spectral hulls for scalar compressions of normal matrices -/

open Matrix Polynomial Finset

namespace SpectralHullMultiplicity

private def labels : Fin 3 → ℂ := ![Complex.I, 0, Complex.I]
private def repeatedMatrix : Matrix (Fin 3) (Fin 3) ℂ := diagonal labels
private def proj : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 1]
private def chosen : Finset (Fin 3) := {0, 2}

private lemma normal_repeat : IsStarNormal repeatedMatrix := by
  constructor
  change (diagonal labels)ᴴ * diagonal labels = diagonal labels * (diagonal labels)ᴴ
  simp [diagonal_conjTranspose, diagonal_mul_diagonal, mul_comm]

private lemma proj_herm : proj.IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  fin_cases i <;> simp [isSelfAdjoint_iff]

private lemma proj_id : proj * proj = proj := by
  rw [proj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num

private lemma proj_rank : proj.rank = 2 := by
  rw [proj, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter]
  norm_num [Fin.sum_univ_three]

private lemma proj_comp : proj * repeatedMatrix * proj = Complex.I • proj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [proj, repeatedMatrix, labels, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.smul_apply]

private lemma selected_labels : labels '' (chosen : Set (Fin 3)) = {Complex.I} := by
  ext z
  simp [chosen, labels, Set.image_insert_eq]

example : chosen.card = 2 ∧ labels '' (chosen : Set (Fin 3)) = {Complex.I} :=
  ⟨by decide, selected_labels⟩

example : Complex.I ∈ convexHull ℝ (labels '' (chosen : Set (Fin 3))) := by
  exact Matrix.mem_convexHull_eigenvalues_of_normal_compression (k := 2) repeatedMatrix
    normal_repeat labels (Matrix.charpoly_diagonal _) (by norm_num) proj proj_herm
    proj_id proj_rank Complex.I proj_comp chosen (by decide)

example : star Complex.I ∉ convexHull ℝ (labels '' (chosen : Set (Fin 3))) := by
  rw [selected_labels, convexHull_singleton]
  simp only [Set.mem_singleton_iff]
  intro h
  have := congrArg Complex.im h
  norm_num [Complex.star_def] at this

-- A different labelling puts the same two eigenvalues at indices 1 and 2.
example :
    let d : Fin 3 → ℂ := ![0, Complex.I, Complex.I]
    let S : Finset (Fin 3) := {1, 2}
    Complex.I ∈ convexHull ℝ (d '' (S : Set (Fin 3))) := by
  dsimp only
  apply Matrix.mem_convexHull_eigenvalues_of_normal_compression (k := 2) repeatedMatrix
    normal_repeat _ _ (by norm_num) proj proj_herm proj_id proj_rank
    Complex.I proj_comp _ (by decide)
  rw [repeatedMatrix, Matrix.charpoly_diagonal, Fin.prod_univ_three, Fin.prod_univ_three]
  change (X - C Complex.I) * (X - C 0) * (X - C Complex.I) =
    (X - C 0) * (X - C Complex.I) * (X - C Complex.I)
  ring

end SpectralHullMultiplicity

open Matrix Polynomial Complex

namespace NormalHullTest

noncomputable section

private def z : ℂ := 2 * I

private def d : Fin 4 → ℂ := ![1 + z, -1 + z, 6 * I, I]

private def A := diagonal d

private lemma charpoly_A : A.charpoly = ∏ j, (X - C (d j)) := charpoly_diagonal d

example : IsStarNormal A := by
  constructor
  rw [star_eq_conjTranspose, A, diagonal_conjTranspose]
  exact commute_diagonal _ _

example : z ∉ spectrum ℂ A := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_A, Fin.prod_univ_four]
  norm_num [d, z, Complex.ext_iff]

private lemma mean_im : (A.trace / 4).im = 11 / 4 := by
  norm_num [A, trace_diagonal, Fin.sum_univ_four, d, z, Complex.div_im]

-- The columns span the two compression directions. The rows of W are their normalized duals.
private def U : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 1, 0; 0, 1; 0, 2]

private def W : Matrix (Fin 2) (Fin 4) ℂ := !![1 / 2, 1 / 2, 0, 0; 0, 0, 1 / 5, 2 / 5]

private def P := U * W

private lemma dual_mul : W * U = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, U, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private lemma hermitian_P : P.IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, U, W, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

private lemma idempotent_P : P * P = P := by
  change (U * W) * (U * W) = U * W
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U W U, dual_mul, Matrix.mul_one]

private lemma rank_P : P.rank = 2 := by
  refine le_antisymm ((rank_mul_le_left U W).trans U.rank_le_width) ?_
  have hPU : P * U = U := by rw [P, Matrix.mul_assoc, dual_mul, Matrix.mul_one]
  calc
    2 = (W * U).rank := by simp [dual_mul]
    _ ≤ U.rank := rank_mul_le_right W U
    _ = (P * U).rank := congrArg Matrix.rank hPU.symm
    _ ≤ P.rank := rank_mul_le_left P U

private lemma compressed_coordinates : W * A * U = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, A, U, z, d, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      Matrix.vecMul_diagonal] <;> ring

private lemma compression : P * A * P = z • P := by
  change (U * W) * A * (U * W) = z • (U * W)
  calc
    _ = U * (W * A * U) * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [compressed_coordinates, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

example : ∃ Q : Matrix (Fin 4) (Fin 4) ℂ,
    Q.IsHermitian ∧ Q * Q = Q ∧ Q.rank = 2 ∧ Q * A * Q = z • Q :=
  ⟨P, hermitian_P, idempotent_P, rank_P, compression⟩

private lemma normal_A : IsStarNormal A := by
  constructor
  change (diagonal d)ᴴ * diagonal d = diagonal d * (diagonal d)ᴴ
  simp [diagonal_conjTranspose, diagonal_mul_diagonal, mul_comm]

-- The public theorem at a compression value that is not an eigenvalue, for every three indices.
example (s : Finset (Fin 4)) (hs : s.card = 3) : z ∈ convexHull ℝ (d '' (s : Set (Fin 4))) :=
  Matrix.mem_convexHull_eigenvalues_of_normal_compression (k := 2) A normal_A d charpoly_A
    (by norm_num) P hermitian_P idempotent_P rank_P z compression s hs

private lemma horizontal : z ∈ segment ℝ (d 0) (d 1) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  apply Complex.ext <;> norm_num [d, z, Complex.add_re, Complex.add_im]

private lemma vertical : z ∈ segment ℝ (d 2) (d 3) := by
  refine ⟨1 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
  apply Complex.ext <;> norm_num [d, z, Complex.add_re, Complex.add_im]

private lemma mem_three (s : Finset (Fin 4)) (hs : s.card = 3) :
    z ∈ convexHull ℝ (d '' (s : Set (Fin 4))) := by
  have pairs : ∀ t : Finset (Fin 4), t.card = 3 →
      (0 ∈ t ∧ 1 ∈ t) ∨ (2 ∈ t ∧ 3 ∈ t) := by decide
  have mem {i : Fin 4} (hi : i ∈ s) : d i ∈ d '' (s : Set (Fin 4)) := ⟨i, hi, rfl⟩
  rcases pairs s hs with ⟨h₀, h₁⟩ | ⟨h₂, h₃⟩
  · exact segment_subset_convexHull (mem h₀) (mem h₁) horizontal
  · exact segment_subset_convexHull (mem h₂) (mem h₃) vertical

private def lowerIndices : Finset (Fin 4) := {0, 1, 3}

private def lowerHull := convexHull ℝ (d '' (lowerIndices : Set (Fin 4)))

-- The correct triangle contains the compression value, but neither of two tempting substitutes.
example : z ∈ lowerHull ∧ star z ∉ lowerHull ∧ A.trace / 4 ∉ lowerHull := by
  have strip : lowerHull ⊆ imLm ⁻¹' Set.Icc (1 : ℝ) 2 := by
    apply convexHull_min _ ((convex_Icc _ _).linear_preimage imLm)
    rintro _ ⟨j, hj, rfl⟩
    change 1 ≤ (d j).im ∧ (d j).im ≤ 2
    fin_cases j <;> norm_num [d, z]
    norm_num [lowerIndices] at hj
  refine ⟨mem_three _ (by decide), fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : 1 ≤ (star z).im := (strip h).1
    norm_num [z, Complex.star_def] at h₁
  · have h₂ : (A.trace / 4).im ≤ 2 := (strip h).2
    rw [mean_im] at h₂
    norm_num at h₂

-- Removing index 1 leaves an edge on the line Im(w) - Re(w) = 1, which misses z.
example : ({0, 3} : Finset (Fin 4)).card = 4 - 2 ∧
    z ∉ convexHull ℝ (d '' (↑({0, 3} : Finset (Fin 4)) : Set (Fin 4))) := by
  refine ⟨by decide, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    convexHull_pair]
  rintro ⟨a, b, _, _, hab, heq⟩
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  norm_num [d, z, Complex.add_re, Complex.add_im] at hr hi
  linarith

end

end NormalHullTest
