/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ResidualDeterminantBound
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix.ResidualDeterminantTests

open Finset LinearMap
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

-- The scalar case: both sides equal |z-a| for every complex shift and every phase of v.
example (a z : ℂ) (v : E 1) (hv : ‖v‖ = 1) :
    let A := a • (1 : M 1)
    ‖(z • 1 - A).det‖ = ‖z - a‖ ∧
    ‖z • v - A.toEuclideanLin v‖ * (∏ j ∈ range 0, (‖z‖ + A.toEuclideanLin.singularValues j)) =
      ‖z - a‖ := by
  dsimp only
  constructor
  · simp [Matrix.sub_apply, Matrix.smul_apply]
  · rw [map_smul, show (1 : M 1).toEuclideanLin = LinearMap.id from toLpLin_one 2]
    simp [← sub_smul, norm_smul, hv]

-- For the zero matrix in any positive dimension, the determinant and residual bound agree.
example (n : ℕ) (z : ℂ) (v : E (n + 1)) (hv : ‖v‖ = 1) :
    let A := (0 : M (n + 1))
    ‖(z • 1 - A).det‖ = ‖z‖ ^ (n + 1) ∧
    ‖z • v - A.toEuclideanLin v‖ * (∏ j ∈ range n, (‖z‖ + A.toEuclideanLin.singularValues j)) =
      ‖z‖ ^ (n + 1) := by
  simp [norm_smul, hv, pow_succ, mul_comm]

-- An invertible, nonnormal weighted swap. At shift zero and v=e₀ the bound is 6 ≤ 2·3.
private def swap : M 2 := !![0, 3; 2, 0]
private noncomputable def v : E 2 := EuclideanSpace.single 0 1

private lemma coords (x : E 2) : swap.toEuclideanLin x 0 = 3 * x 1 ∧
    swap.toEuclideanLin x 1 = 2 * x 0 := by
  change (swap *ᵥ x.ofLp) 0 = _ ∧ (swap *ᵥ x.ofLp) 1 = _
  simp [swap, mulVec, dotProduct, Fin.sum_univ_two]

private lemma unit_v : ‖v‖ = 1 := by simp [v]
private lemma norm_swap_v : ‖swap.toEuclideanLin v‖ = 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (coords v).1, (coords v).2]
  norm_num [v, PiLp.single_apply]

example : swapᴴ * swap ≠ swap * swapᴴ ∧ ‖swap.det‖ = 6 ∧ ‖swap.toEuclideanLin v‖ = 2 ∧
    swap.toEuclideanLin.singularValues 0 = 3 := by
  have hdet : swap.det = -6 := by norm_num [swap, det_fin_two]
  have hnorm : ‖swap.det‖ = 6 := by rw [hdet]; norm_num
  refine ⟨?_, hnorm, norm_swap_v, le_antisymm ?_ ?_⟩
  · intro h; have eq := congrArg (fun T : M 2 => T 0 0) h
    change (∑ k : Fin 2, star (swap k 0) * swap k 0) =
      ∑ k : Fin 2, swap 0 k * star (swap 0 k) at eq
    norm_num [swap, Fin.sum_univ_two, map_ofNat] at eq
  · rw [← opNorm_eq_singularValues_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num); intro x
    change ‖swap.toEuclideanLin x‖ ≤ 3 * ‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, (coords x).1, (coords x).2, norm_mul, norm_mul]
    norm_num; nlinarith [sq_nonneg ‖x 0‖]
  · have h := norm_det_shift_le_residual_prod swap 0 v unit_v
    simp [det_neg, hnorm, norm_swap_v] at h; linarith

-- If z is an eigenvalue, the eigenvector has zero residual and the minimum perturbation is zero.
example {n : ℕ} (A : M (n + 1)) (z : ℂ) (x : E (n + 1)) (hx : ‖x‖ = 1)
    (he : A.toEuclideanLin x = z • x) :
    ‖z • x - A.toEuclideanLin x‖ = 0 ∧
    IsLeast {t : ℝ | ∃ D : M (n + 1), Module.End.HasEigenvalue (A + D).toEuclideanLin z ∧
      ‖D.toEuclideanLin.toContinuousLinearMap‖ = t} 0 := by
  have h := isLeast_eigenvalue_perturbation_rank_one A z
  have hz : ‖z • x - A.toEuclideanLin x‖ = 0 := by rw [he, sub_self, norm_zero]
  have lo := h.1.2 (show (0 : ℝ) ∈ _ from ⟨x, hx, hz⟩)
  exact ⟨hz, le_antisymm lo ((z • 1 - A).toEuclideanLin.singularValues_nonneg n) ▸ h.2.1⟩

end Matrix.ResidualDeterminantTests
