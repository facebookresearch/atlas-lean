/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GohbergSemencul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Reconstruction from two solves, without nonzero leading minors -/

open Matrix MetaMathlibExt

namespace GohbergTests

-- The first leading minor is zero, the two triangular corrections are nontrivial, and
-- the inverse is nonsymmetric. We verify the first and last solves, not a full inverse.
private abbrev T : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 2; 1, 0, 1; 3, 1, 0]
private noncomputable abbrev x : Fin 3 → ℝ := ![-1 / 5, 3 / 5, 1 / 5]
private noncomputable abbrev y : Fin 3 → ℝ := ![1 / 5, 2 / 5, -1 / 5]

private lemma toeplitz : IsToeplitzMatrix T := by
  refine ⟨fun k ↦ if k = 0 then 0 else if k = 2 then 3 else if k = -2 then 2 else 1, ?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [T]

example : T 0 0 = 0 ∧ T⁻¹ = (1 / 5 : ℝ) • !![-1, 2, 1; 3, -6, 2; 1, 3, -1] := by
  have hd : IsUnit T.det := isUnit_iff_ne_zero.mpr (by rw [det_fin_three]; norm_num [T])
  have first : T *ᵥ x = Pi.single 0 1 := by
    funext i; fin_cases i <;>
      norm_num [T, x, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  have last : T *ᵥ y = Pi.single (Fin.last 2) 1 := by
    funext i; fin_cases i <;>
      norm_num [T, y, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  have col {v : Fin 3 → ℝ} {j : Fin 3} (h : T *ᵥ v = Pi.single j 1) : T⁻¹.col j = v := by
    rw [← mulVec_single_one, ← h, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  have left := col first
  have right := col last
  have nz : T⁻¹ 0 0 ≠ 0 := by change T⁻¹.col 0 0 ≠ 0; rw [left]; norm_num [x]
  refine ⟨rfl, ?_⟩
  have formula := inv_eq_gohberg_semencul T toeplitz ((isUnit_iff_isUnit_det _).2 hd) nz
  dsimp only at formula; rw [left, right] at formula; rw [formula]
  have sum₃ (f : Fin (2 + 1) → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  have cons₂ (a : ℝ) (v : Fin 2 → ℝ) : Fin.cons (α := fun _ ↦ ℝ) a v 2 = v 1 := rfl
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [lowerToeplitz, x, y, Matrix.mul_apply, sum₃, cons₂, Fin.rev, Fin.ofNat]

end GohbergTests
