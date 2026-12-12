/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.TwoSidedPowerBounded
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.TwoSidedPowerBounded

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev S : M := !![1, 1; 0, -1]
private abbrev A : M := !![1, 2; 0, -1]

private lemma invol (a : ℂ) : (!![1, a; 0, -1] : M) * !![1, a; 0, -1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- This nonunitary involution is conjugate by a nonunitary matrix to diag(1,-1).
example : A ∉ unitaryGroup (Fin 2) ℂ ∧
    ∃ C : ℝ, ∀ j : ℤ, ‖((⟨A, A, invol 2, invol 2⟩ : Mˣ) ^ j).val‖ ≤ C := by
  constructor
  · intro h; have e := congrFun (congrFun (mem_unitaryGroup_iff'.mp h) 1) 1
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
      map_ofNat, one_apply] at e
  · apply (similar_unitary_iff_bounded_zpow _).mp
    refine ⟨⟨S, S, invol 1, invol 1⟩, ?_⟩
    have eq : S * A * S = diagonal (![1, -1] : Fin 2 → ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, S, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, diagonal_apply]
    change S * A * S ∈ unitaryGroup _ _
    rw [eq, mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; fin_cases i <;> simp

-- A scalar contraction has bounded nonnegative powers but is not similar to a unitary:
-- negative powers cannot be omitted.
example : let T := Units.map (algebraMap ℂ M).toMonoidHom (Units.mk0 (1 / 2) (by norm_num))
    (∀ n : ℕ, ‖T.val ^ n‖ ≤ 1) ∧ ¬ ∃ C : ℝ, ∀ j : ℤ, ‖(T ^ j).val‖ ≤ C := by
  intro T
  have norm : ‖T.val‖ = 1 / 2 := by
    change ‖algebraMap ℂ M (1 / 2)‖ = _; rw [norm_algebraMap]; norm_num [norm_div]
  have small : ‖T.val‖ ≤ 1 := by rw [norm]; norm_num
  refine ⟨fun n ↦ (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) small), ?_⟩
  intro h
  obtain ⟨P, hp⟩ := (similar_unitary_iff_bounded_zpow T).mpr h
  have comm : Commute P.val T.val := (Algebra.commutes (1 / 2 : ℂ) P.val).symm
  rw [comm.eq, mul_assoc, P.mul_inv, mul_one] at hp
  have h1 := CStarRing.norm_coe_unitary (⟨T.val, hp⟩ : unitaryGroup _ _)
  change ‖T.val‖ = 1 at h1
  linarith

end MathlibExtTest.Analysis.Matrix.TwoSidedPowerBounded
