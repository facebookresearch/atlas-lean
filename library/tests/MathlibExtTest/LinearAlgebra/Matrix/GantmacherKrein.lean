/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GantmacherKrein
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The order-three exponent is attained, and one missing direction prevents oscillation -/

open Matrix MetaMathlibExt

namespace GantmacherKreinTest

private abbrev T : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 2, 1; 0, 1, 2]

private lemma minors_two (a b c d : Fin 3) (ab : a < b) (cd : c < d) :
    0 ≤ T a c * T b d - T a d * T b c := by
  fin_cases a <;> fin_cases b <;> norm_num at ab
  all_goals fin_cases c <;> fin_cases d <;> norm_num at cd <;> norm_num [T]

private lemma tridiagonal_tn : T.IsTotallyNonneg := by
  intro k r c hr hc
  have le : k ≤ 3 := by simpa using Fintype.card_le_of_injective r hr.injective
  interval_cases k
  · simp
  · rw [det_fin_one]; change 0 ≤ T (r 0) (c 0)
    generalize r 0 = i; generalize c 0 = j; fin_cases i <;> fin_cases j <;> norm_num [T]
  · rw [det_fin_two]; exact minors_two _ _ _ _ (hr (by decide : (0 : Fin 2) < 1))
      (hc (by decide : (0 : Fin 2) < 1))
  · rw [hr.eq_id, hc.eq_id, submatrix_id_id]; norm_num [T, det_fin_three]

-- The original matrix has zero corner entries. Its square has every ordered minor positive.
example : ¬T.HasPositiveMinors ∧ (T ^ 2).HasPositiveMinors := by
  constructor
  · intro tp; have pos := tp.entry_pos 0 2; norm_num [T] at pos
  · apply (gantmacher_krein_oscillation_iff (by decide : 2 ≤ 3) T tridiagonal_tn).2
    refine ⟨by norm_num [T, det_fin_three], ?_⟩
    intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [T]

private abbrev U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

-- This nonsingular TN matrix has a positive first superdiagonal, but no positive power is TP.
example : ¬ ∃ k : ℕ, 0 < k ∧ (U ^ k).HasPositiveMinors := by
  have tn : U.IsTotallyNonneg := by
    intro k r c hr hc
    have le : k ≤ 2 := by simpa using Fintype.card_le_of_injective r hr.injective
    interval_cases k
    · simp
    · rw [det_fin_one]; change 0 ≤ U (r 0) (c 0)
      generalize r 0 = i; generalize c 0 = j; fin_cases i <;> fin_cases j <;> norm_num [U]
    · rw [hr.eq_id, hc.eq_id, submatrix_id_id]; norm_num [U, det_fin_two]
  intro h
  have near := ((gantmacher_krein_oscillation_iff (by decide : 2 ≤ 2) U tn).1.mp h).2 0 1 rfl
  norm_num [U] at near

end GantmacherKreinTest
