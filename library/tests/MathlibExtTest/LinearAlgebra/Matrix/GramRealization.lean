/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GramRealization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

open Matrix WantedExt.LinearAlgebra.Matrix.GramRealizationWanted

-- Exact boundary `m = d = 1`, positive scalar realization and sign uniqueness.
example :
    (∃ P : Matrix (Fin 1) (Fin 1) ℝ, !![(4 : ℝ)] = Pᵀ * P) ∧
      ∃ U ∈ orthogonalGroup (Fin 1) ℝ, !![(-2 : ℝ)] = U * !![(2 : ℝ)] := by
  have hG : (!![(4 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp
  have h := gram_realization 1 1 (by omega) (by omega) !![(4 : ℝ)] hG
  refine ⟨⟨!![(2 : ℝ)], by
    ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]⟩, ?_⟩
  exact h.2 !![(2 : ℝ)] !![(-2 : ℝ)]
    (by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply])
    (by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply])

-- Degenerate zero matrix `G = 0` (`m = 2, d = 2`): construct a factor via `.1.mpr`.
example : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, (0 : Matrix (Fin 2) (Fin 2) ℝ) = Pᵀ * P := by
  have hpsd : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.zero
  have hr : (0 : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 2 := by
    rw [Matrix.rank_zero]
    exact Nat.zero_le 2
  exact (gram_realization 2 2 (by omega) (by omega) 0 hpsd.isHermitian).1.mpr ⟨hpsd, hr⟩

-- Exact boundary `rank G = d = 1` with `m = 2` on `diag(1, 0)`: construct a factor via `.1.mpr`.
example : ∃ P : Matrix (Fin 1) (Fin 2) ℝ, diagonal ![(1 : ℝ), 0] = Pᵀ * P := by
  have hnn : ∀ i : Fin 2, 0 ≤ (![(1 : ℝ), 0] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hpsd : (diagonal ![(1 : ℝ), 0]).PosSemidef := Matrix.PosSemidef.diagonal hnn
  have hr : (diagonal ![(1 : ℝ), 0]).rank ≤ 1 := by
    rw [Matrix.rank_diagonal]
    have hsub :
        (Finset.univ.filter fun i : Fin 2 =>
          (![(1 : ℝ), 0] : Fin 2 → ℝ) i ≠ 0) ⊆ {0} := by
      intro i hi
      fin_cases i
      · simp
      · simp at hi
    rw [Fintype.card_subtype]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
  exact (gram_realization 2 1 (by omega) (by omega) _ hpsd.isHermitian).1.mpr ⟨hpsd, hr⟩

-- Non-PSD symmetric matrix has no Gram realization.
example : ¬ ∃ P : Matrix (Fin 1) (Fin 1) ℝ, !![(-1 : ℝ)] = Pᵀ * P := by
  have hG : (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp
  intro h
  have hpsd := ((gram_realization 1 1 (by omega) (by omega) !![(-1 : ℝ)] hG).1.mp h).1
  have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simp [dotProduct, Matrix.mulVec] at hnn
  norm_num at hnn

-- PSD matrix of rank 2 has no `1 × 2` realization (`rank G > d`).
example : ¬ ∃ P : Matrix (Fin 1) (Fin 2) ℝ, (1 : Matrix (Fin 2) (Fin 2) ℝ) = Pᵀ * P := by
  have hG : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := isHermitian_one
  intro h
  have hr := ((gram_realization 2 1 (by omega) (by omega) 1 hG).1.mp h).2
  rw [Matrix.rank_one, Fintype.card_fin] at hr
  omega

-- Exact boundary `rank G = d = 1` with `m = 2` (rank-deficient PSD matrix).
example : (!![(1 : ℝ), 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    (!![(1 : ℝ), 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
  have hG : (!![(1 : ℝ), 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine (gram_realization 2 1 (by omega) (by omega) !![(1 : ℝ), 1; 1, 1] hG).1.mp ?_
  refine ⟨!![(1 : ℝ), 1], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

-- Non-trivial orthogonal equivalence when `rank G < d` (`m = 2, d = 2`).
example : ∃ U ∈ orthogonalGroup (Fin 2) ℝ,
    (!![(0 : ℝ), 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      U * !![(1 : ℝ), 0; 0, 0] := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
  have hG : G.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  exact (gram_realization 2 2 (by omega) (by omega) G hG).2
    !![(1 : ℝ), 0; 0, 0] !![(0 : ℝ), 0; 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.mul_apply, Fin.sum_univ_two])

-- Over-parameterized case `m = 1, d = 2`: distinct embeddings differ by `U ∈ O(2)`.
example : ∃ U ∈ orthogonalGroup (Fin 2) ℝ,
    (!![(0 : ℝ); 3] : Matrix (Fin 2) (Fin 1) ℝ) = U * !![(3 : ℝ); 0] := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := !![(9 : ℝ)]
  have hG : G.IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp [G]
  exact (gram_realization 1 2 (by omega) (by omega) G hG).2
    !![(3 : ℝ); 0] !![(0 : ℝ); 3]
    (by ext i j; fin_cases i; fin_cases j; norm_num [G, Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i; fin_cases j; norm_num [G, Matrix.mul_apply, Fin.sum_univ_two])
