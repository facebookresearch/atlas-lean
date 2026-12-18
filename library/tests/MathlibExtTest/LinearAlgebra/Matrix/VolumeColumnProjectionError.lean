/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.VolumeColumnProjectionError
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Three sample sizes for a matrix with unequal, and zero, column weights -/

open Matrix

namespace ColumnVolumeTests

private abbrev A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0]
private abbrev C (S : Finset (Fin 3)) := A.submatrix id (fun i : S ↦ (i : Fin 3))
private noncomputable abbrev W (S : Finset (Fin 3)) := ((C S)ᵀ * C S).det
private noncomputable abbrev Z (k : ℕ) := ∑ S ∈ Finset.univ.powersetCard k, W S
private noncomputable abbrev mean (k : ℕ) :=
  (∑ S ∈ Finset.univ.powersetCard k,
    W S * ∑ i, ∑ j, ((A - C S * (C S).moorePenrose * A) i j) ^ 2) / Z k

private lemma weights (S : Finset (Fin 3)) : W S = ∏ j ∈ S, (![1, 4, 0] : Fin 3 → ℝ) j := by
  classical
  have gram : Aᵀ * A = diagonal ![1, 4, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have eq : (C S)ᵀ * C S = diagonal (fun j : S ↦ (![1, 4, 0] : Fin 3 → ℝ) j.val) := by
    change (Aᵀ * A).submatrix (fun j : S ↦ j.val) (fun j : S ↦ j.val) = _
    rw [gram]; ext i j
    change (if i.val = j.val then _ else 0) = if i = j then _ else 0
    simp only [Subtype.val_inj]
  unfold W; rw [eq, det_diagonal]; exact Finset.prod_attach S _

-- With one sampled column, the two possible nonzero-weight outcomes leave squared errors
-- 4 and 1 and have weights 1 and 4. The zero column contributes no mass.
example : mean 0 = 5 ∧ mean 1 = 8 / 5 ∧ mean 2 = 0 := by
  have sub : A.submatrix id (![0, 1] : Fin 2 → Fin 3) = diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have rankA : 2 ≤ A.rank := by
    have h := rank_submatrix_le A id (![0, 1] : Fin 2 → Fin 3)
    rw [sub, rank_of_det_ne_zero (by norm_num [det_fin_two, diagonal]), Fintype.card_fin] at h
    exact h
  have s₁ : Finset.univ.powersetCard 1 = ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) := by decide
  have s₂ : Finset.univ.powersetCard 2 =
      ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
  have s₃ : Finset.univ.powersetCard 3 = ({Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have z₀ : Z 0 = 1 := by simp [Z, weights]
  have z₁ : Z 1 = 5 := by norm_num [Z, s₁, weights, Finset.sum_insert]
  have z₂ : Z 2 = 4 := by
    norm_num [Z, s₂, weights, Finset.sum_insert, Finset.prod_insert,
      show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide,
      show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide]
  have z₃ : Z 3 = 0 := by norm_num [Z, s₃, weights, Fin.prod_univ_three]
  have f (k : ℕ) (hk : k ≤ A.rank) : mean k = (k + 1 : ℝ) * Z (k + 1) / Z k :=
    (volume_sampling_column_projection_error A hk).2.2
  rw [f 0 (by omega), f 1 (by omega), f 2 rankA, z₀, z₁, z₂, z₃]; norm_num

end ColumnVolumeTests
