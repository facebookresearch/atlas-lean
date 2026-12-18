/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.FirstAntieigenvalue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Real Polynomial

namespace MathlibExtTest.Analysis.Matrix.FirstAntieigenvalue

-- On a line the extreme eigenvalues coincide, so an extreme unit eigenvector alone suffices.
example (A : Matrix (Fin 1) (Fin 1) ℝ) (ha : A.PosDef) :
    IsLeast {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = 1 ∧
      inner ℝ x (A.toEuclideanLin x) / ‖A.toEuclideanLin x‖ = r} 1 := by
  obtain ⟨hmin, u, v, hu, _, heu, _, _⟩ := ha.first_antieigenvalue
  let h := isSymmetric_toEuclideanLin_iff.mpr ha.isHermitian
  let m := h.eigenvalues finrank_euclideanSpace_fin 0
  have hp : 0 < m := by
    have hpos := ha.re_dotProduct_pos (x := u.ofLp) (fun hz =>
      (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)) (WithLp.ofLp_injective 2 hz))
    have hi : 0 < inner ℝ u (A.toEuclideanLin u) := by
      change 0 < (A *ᵥ u.ofLp) ⬝ᵥ star u.ofLp; rw [dotProduct_comm]; exact hpos
    change A.toEuclideanLin u = m • u at heu
    simpa [heu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] using hi
  change IsLeast _ (2 * sqrt (m * m) / (m + m)) at hmin
  rwa [Real.sqrt_mul_self hp.le, show 2 * m / (m + m) = 1 by field_simp; ring] at hmin

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
private lemma pd : A.PosDef := PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

-- A genuine turning angle: diag(1,4) has least cosine 4/5, witnessed by (2,1)/√5,
-- not by either coordinate eigenvector. Scaling both endpoints equally would miss this vector.
example : let T := A.toEuclideanLin
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / sqrt 5, 1 / sqrt 5]
    IsLeast {r : ℝ | ∃ y, ‖y‖ = 1 ∧ inner ℝ y (T y) / ‖T y‖ = r} (4 / 5) ∧
      ‖x‖ = 1 ∧ inner ℝ x (T x) / ‖T x‖ = 4 / 5 := by
  intro T x
  let h := isSymmetric_toEuclideanLin_iff.mpr pd.isHermitian
  let e := h.eigenvalues finrank_euclideanSpace_fin
  have hp : T.charpoly = A.charpoly := by
    rw [← T.charpoly_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    dsimp only [T]; rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have he := h.charpoly_eq finrank_euclideanSpace_fin
  change T.charpoly = _ at he
  rw [hp, charpoly_diagonal, Fin.prod_univ_two, Fin.prod_univ_two] at he
  change (X - C 1) * (X - C 4) = (X - C (e 0)) * (X - C (e 1)) at he
  have h1 := congrArg (Polynomial.eval 1) he
  have h4 := congrArg (Polynomial.eval 4) he
  have hord : e 1 ≤ e 0 :=
    h.eigenvalues_antitone finrank_euclideanSpace_fin (by decide : (0 : Fin 2) ≤ 1)
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero,
    eq_comm (a := (0 : ℝ)), mul_eq_zero, sub_eq_zero] at h1 h4
  have hlim : e 1 = 1 ∧ e 0 = 4 := by
    rcases h1 with h1 | h1 <;> rcases h4 with h4 | h4 <;> constructor <;> linarith
  have hmin := pd.first_antieigenvalue.1
  change IsLeast _ (2 * sqrt (e 1 * e 0) / (e 1 + e 0)) at hmin
  have hs4 : sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hlim.1, hlim.2, one_mul, hs4, show (2 : ℝ) * 2 / (1 + 4) = 4 / 5 by norm_num] at hmin
  refine ⟨hmin, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, div_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  · have hy : T x = WithLp.toLp 2 ![2 / sqrt 5, 4 / sqrt 5] := by
      ext i; fin_cases i <;> norm_num [T, A, x, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hn : ‖T x‖ = 2 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp; rw [hy, EuclideanSpace.real_norm_sq_eq]
      norm_num [Fin.sum_univ_two, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hn, hy]
    change ((![2 / sqrt 5, 4 / sqrt 5] : Fin 2 → ℝ) ⬝ᵥ star ![2 / sqrt 5, 1 / sqrt 5]) / 2 = _
    simp [dotProduct, Fin.sum_univ_two]; field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

end MathlibExtTest.Analysis.Matrix.FirstAntieigenvalue
