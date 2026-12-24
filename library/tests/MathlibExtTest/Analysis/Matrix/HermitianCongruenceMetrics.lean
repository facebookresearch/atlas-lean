/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HermitianCongruenceMetrics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singular pencils and a certificate of metric infeasibility

The equations do not require a nonsingular pencil member, nor do they require the original
matrices to commute. In the negative example an off-diagonal equation forces the first
diagonal entry of the unknown metric to vanish, which rules out positive definiteness.
-/

open scoped ComplexOrder

namespace Matrix.CongruenceMetrics.Examples

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev diagonalizes {m n : ℕ} (C : Fin m → M n) (S : M n) :=
  IsUnit S ∧ ∃ d : Fin m → Fin n → ℝ, ∀ i, Sᴴ * C i * S = diagonal (fun j ↦ (d i j : ℂ))
private abbrev feasible {m n : ℕ} (C : Fin m → M n) (X : M n) :=
  X.PosDef ∧ ∀ i j, C i * X * C j = C j * X * C i

private def J : Fin 2 → M 2 := ![!![1, 1; 1, 1], !![2, 2; 2, 2]]
private def S : M 2 := !![1, -1; 0, 1]
private def X : M 2 := !![2, -1; -1, 1]

example : (∀ a b : ℂ, ¬IsUnit (a • J 0 + b • J 1)) ∧ diagonalizes J S ∧ feasible J X := by
  have hj (i) : (J i).IsHermitian := by
    ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [J, conjTranspose_apply]
  have diag : diagonalizes J S := by
    refine ⟨(isUnit_iff_isUnit_det _).mpr (by rw [det_fin_two]; norm_num [S]),
      ![![1, 0], ![2, 0]], ?_⟩
    intro i; ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [S, J, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, diagonal_apply,
        vecMul, dotProduct]
  refine ⟨?_, diag, (simultaneous_iff_positive_metric J hj).2 X |>.mpr ⟨S, diag, ?_⟩⟩
  · intro a b; rw [isUnit_iff_isUnit_det, det_fin_two]; simp [J]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, X, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, vecMul, dotProduct]

-- These two singular forms are not proportional and do not commute. Their third coordinate
-- lies in a common kernel, so every pencil member is still singular.
private def E : Fin 2 → M 3 := ![!![1, 0, 0; 0, 0, 0; 0, 0, 0], !![1, 1, 0; 1, 1, 0; 0, 0, 0]]
private def G : M 3 := !![1, 0, 0; -1, 1, 0; 0, 0, 1]

example : (∀ a b : ℂ, ¬IsUnit (a • E 0 + b • E 1)) ∧ ¬Commute (E 0) (E 1) ∧
    ∃ S : M 3, diagonalizes E S := by
  refine ⟨?_, ?_, G, ?_, ![![1, 0, 0], ![0, 1, 0]], ?_⟩
  · intro a b; rw [isUnit_iff_isUnit_det, det_fin_three]; simp [E]
  · intro h; have v := congrArg (fun T : M 3 ↦ T 0 1) h.eq
    norm_num [E, Matrix.mul_apply, Fin.sum_univ_succ] at v
  · rw [isUnit_iff_isUnit_det, det_fin_three]; norm_num [G]
  · intro i; ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [G, E, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, diagonal_apply,
        vecMul, dotProduct]

private def F : Fin 2 → M 2 := ![!![0, 1; 1, 0], !![1, 0; 0, 0]]
private lemma no_metric : ¬∃ X : M 2, feasible F X := by
  rintro ⟨T, hp, h⟩
  have eq := congrArg (fun A : M 2 ↦ A 1 0) (h 0 1)
  simp [F, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] at eq
  exact hp.diag_pos.ne' eq

private lemma no_basis : ¬∃ S : M 2, diagonalizes F S := by
  have hf (i) : (F i).IsHermitian := by
    ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [F, conjTranspose_apply]
  exact fun h ↦ no_metric ((simultaneous_iff_positive_metric F hf).1.mp h)

example : ¬∃ S : M 2, diagonalizes F S := no_basis

end Matrix.CongruenceMetrics.Examples
