/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.VolumeWeightedLeastSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Interpolation weights on a full-rank design with a singular pair of rows -/

open Matrix Set.powersetCard

namespace VolumeWeightedTests

private abbrev A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 2, 0; 0, 1]
private noncomputable abbrev U : Matrix (Fin 2) (Fin 3) ℝ := !![1 / 5, 2 / 5, 0; 0, 0, 1]

-- Omitting rows 0, 1, 2 gives weights 4, 1, 0; the last subsystem has dependent rows.
example (k : Fin 3) : (A.submatrix k.succAboveOrderEmb id).det ^ 2 = ![4, 1, 0] k := by
  fin_cases k <;> norm_num [A, det_fin_two, submatrix_apply, Fin.succAboveOrderEmb, Fin.succAbove]

-- The positive-weight subsystems fit first coordinates u and v/2 with weights 1 and 4.
-- Their normalized mean gives (u+2v)/5, not the equally weighted mean (u+v/2)/2.
example (u v t : ℝ) : let b := ![u, v, t]
    let rows := fun s : Set.powersetCard (Fin 3) 2 ↦ ofFinEmbEquiv.symm s
    let M := fun s ↦ A.submatrix (rows s) id
    let Z := ∑ s, (M s).det ^ 2
    Z = 5 ∧ Z⁻¹ • (∑ s, (M s).det ^ 2 • ((M s)⁻¹ *ᵥ (b ∘ rows s))) = ![(u + 2 * v) / 5, t] := by
  intro b rows M Z
  have ua : U * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, U, Matrix.mul_apply, Fin.sum_univ_three]
  have full : A.rank = 2 := by
    apply le_antisymm (rank_le_width A)
    have h := rank_mul_le_right U A; rwa [ua, rank_one, Fintype.card_fin] at h
  have pinv : A.moorePenrose = U := by
    symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨by rw [Matrix.mul_assoc, ua, Matrix.mul_one], by rw [ua, Matrix.one_mul], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, U, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [ua, transpose_one]
  have weight : (Aᵀ * A).det = Z := by
    rw [det_mul_eq_sum_minors]; apply Finset.sum_congr rfl
    intro s _; change (M s)ᵀ.det * (M s).det = (M s).det ^ 2; rw [det_transpose, pow_two]
  refine ⟨?_, ?_⟩
  · rw [← weight]; norm_num [A, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  · have mean := (moorePenrose_mulVec_eq_volume_weighted_mean A full b).2
    change A.moorePenrose *ᵥ b = _ at mean; rw [← mean, pinv]
    funext i; fin_cases i <;> simp [U, b, mulVec, dotProduct, Fin.sum_univ_three]; ring

end VolumeWeightedTests
