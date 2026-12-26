/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PartialIsometryFactors
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Module
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.LinearAlgebra.Matrix.PartialIsometryFactors

private abbrev Factors {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (k : ℕ) :=
  ∃ l : List (Matrix n n ℂ), l.length = k ∧ (∀ X ∈ l, X * Xᴴ * X = X) ∧ l.prod = A

-- For one factor the criterion is exactly the partial-isometry identity.
example {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A * Aᴴ * A = A ↔ ‖A‖ ≤ 1 ∧ (1 - Aᴴ * A).rank ≤ finrank ℂ (LinearMap.ker A.mulVecLin) := by
  have one : Factors A 1 ↔ A * Aᴴ * A = A := by
    constructor
    · rintro ⟨l, hl, all, prod⟩; obtain ⟨X, rfl⟩ := List.length_eq_one_iff.mp hl
      rw [List.prod_singleton] at prod; rw [← prod]; exact all X (by simp)
    · intro h; exact ⟨[A], rfl, by simpa using h, by simp⟩
  simpa using one.symm.trans (exists_partialIsometry_factors_iff A 1 (by decide))

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def S : M := diagonal ![3 / 5, 0]

-- One lost dimension, two defect directions: diag(3/5,0) needs exactly two factors.
example : ‖S‖ ≤ 1 ∧ Factors S 2 ∧ ¬ Factors S 1 := by
  have norm : ‖S‖ ≤ 1 := by
    rw [S, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> norm_num [norm_div]
  have rank : S.rank = 1 := by
    rw [S, rank_diagonal, Fintype.card_subtype]
    have set : (Finset.univ.filter fun i : Fin 2 ↦ (![3 / 5, 0] i : ℂ) ≠ 0) = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [set, Finset.card_singleton]
  have dim : finrank ℂ (LinearMap.ker S.mulVecLin) = 1 := by
    have eq := S.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at eq
    rw [Matrix.finrank_range_mulVecLin] at eq
    omega
  have dr : (1 - Sᴴ * S).rank = 2 := by
    apply rank_of_det_ne_zero
    norm_num [det_fin_two, S, diagonal_mul_diagonal, diagonal_conjTranspose, RCLike.star_def,
      map_ofNat]
  refine ⟨norm, (exists_partialIsometry_factors_iff S 2 (by decide)).mpr ⟨norm, ?_⟩, ?_⟩
  · rw [dr, dim]
  · intro f; have h := ((exists_partialIsometry_factors_iff S 1 (by decide)).mp f).2
    rw [dr, dim] at h; omega

end MathlibExtTest.LinearAlgebra.Matrix.PartialIsometryFactors
