/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SignConditionNumberLogLower
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Matrix.SignConditionNumber LinearMap

-- The same positive constant bounds every matrix in both the odd and even non-Hadamard classes.
example : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ a ∈ ({1, 2, 3} : Finset ℕ),
    ∀ A : SignMatrix (4 * k + a),
      1 + ENNReal.ofReal (c * Real.log (4 * k + a : ℕ) / (4 * k + a : ℕ)) ≤
        conditionNumber A.realize := by
  obtain ⟨c, hc, K, h⟩ := exists_log_lower_bound_minimumConditionNumber
  refine ⟨c, hc, K, ?_⟩
  intro k hk a ha A
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  have hp : 0 < 4 * k + a := by omega
  have hbound := h (4 * k + a) hp (by omega) (by omega)
  exact hbound.trans (Finset.inf'_le _ (Finset.mem_univ A))

-- One cannot simply discard the threshold: the order-two sign Hadamard matrix has condition one.
example : minimumConditionNumber ⟨2, by decide⟩ = 1 := by
  let A : SignMatrix 2 := !![false, false; false, true]
  let T := A.realize.toEuclideanLin
  have hG : A.realizeᵀ * A.realize = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, SignMatrix.realize, Matrix.one_apply]
  have hg : T.adjoint ∘ₗ T = (2 : ℝ) • LinearMap.id := by
    rw [← Matrix.toLpLin_one (n := Fin 2) (R := ℝ) 2, ← map_smul, ← hG,
      Matrix.toLpLin_mul_same, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hs (i : ℕ) (hi : i < 2) : T.singularValues i ^ 2 = 2 := by
    have he := T.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := i) (by simpa using hi)
    obtain ⟨v, hmem, hv⟩ := he.exists_hasEigenvector
    have hv' := Module.End.mem_eigenspace_iff.mp hmem
    rw [hg] at hv'; exact smul_left_injective ℝ hv hv'.symm
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  have hne : T.singularValues 1 ≠ 0 := by intro hz; rw [hz] at h1; norm_num at h1
  have heq : T.singularValues 0 = T.singularValues 1 :=
    (sq_eq_sq₀ (T.singularValues_nonneg 0) (T.singularValues_nonneg 1)).mp (h0.trans h1.symm)
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ A)).trans ?_)
    (one_le_minimumConditionNumber _)
  rw [conditionNumber_eq_ratio_of_smallest_ne_zero _ hne]
  change ENNReal.ofReal (T.singularValues 0 / T.singularValues 1) ≤ 1
  simp [heq, hne]
