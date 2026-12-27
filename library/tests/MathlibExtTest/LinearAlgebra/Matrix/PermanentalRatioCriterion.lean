/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PermanentalRatioCriterion
import Mathlib.Tactic

namespace PermanentalRatioTest
open Matrix Matrix.PermanentalRatio Finset Equiv
open scoped Matrix BigOperators

private def full : Block 2 := ⟨2, OrderHom.id, OrderHom.id⟩

private def doubled (k : Fin 2) : Block 2 := ⟨2, OrderHom.const _ k, OrderHom.id⟩

private def squares (_ : Fin 2) : Block 2 := full

private lemma matched : Balanced doubled squares := by
  intro i; fin_cases i <;> decide

private lemma cuts : ∀ i j, northwest doubled i j ≤ northwest squares i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma failed : northwest doubled 0 0 = 1 ∧ northwest squares 0 0 = 2 := by decide

-- Every aligned pair in the repeated-row blocks lies in a different cell. In two full
-- blocks both aligned pairs at the northwest corner lie in the very same cell.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (h : MetaMathlibExt.Matrix.HasPositiveMinors A) :
    permanentProduct A doubled / permanentProduct A squares ≤ 4 := by
  have e := ratio_le_factorials doubled squares matched cuts A h
  norm_num [doubled, Fin.prod_univ_succ, Nat.factorial] at e; exact e

example : ¬∃ K : ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, MetaMathlibExt.Matrix.HasPositiveMinors A →
    permanentProduct A squares / permanentProduct A doubled ≤ K := by
  intro e; have h := (bounded_iff_northwest squares doubled (fun i ↦ ⟨(matched i).1.symm,
    (matched i).2.symm⟩)).mp e 0 0
  rw [failed.1, failed.2] at h; omega

private def witness (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t, 1;1, 3]

private lemma witness_pos {t : ℝ} (ht : 1 ≤ t) : MetaMathlibExt.Matrix.HasPositiveMinors
  (witness t) := by
  intro k r c hr hc
  have le : k ≤ 2 := by simpa using Fintype.card_le_of_injective r hr.injective
  interval_cases k
  · simp
  · rw [det_unique]; change 0 < witness t (r 0) (c 0); generalize r 0 = i; generalize c 0 = j
    fin_cases i <;> fin_cases j <;> simp [witness]; linarith
  · rw [hr.eq_id, hc.eq_id, submatrix_id_id, det_fin_two]; norm_num [witness]; linarith

private lemma perm₂ (A : Matrix (Fin 2) (Fin 2) ℝ) : A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 :=
  by
  classical
  have ne : (1:Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro e; have := Equiv.congr_fun e 0; simp at this
  have en : ({1, Equiv.swap 0 1} : Finset (Perm (Fin 2))) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _); simp [Fintype.card_perm, ne]
  rw [permanent, ← en]; simp [ne, Fin.prod_univ_succ]

private lemma values (t : ℝ) : permanentProduct (witness t) squares = (3 * t + 1) ^ 2 ∧
    permanentProduct (witness t) doubled = 12 * t := by
  constructor
  · change (∏ _ : Fin 2, (witness t).permanent) = _; simp [perm₂, witness]; ring
  · change (∏ k : Fin 2, ((witness t).submatrix (fun _ : Fin 2 ↦ k) id).permanent) = _
    simp only [Fin.prod_univ_two, perm₂, submatrix_apply, id_eq]; simp [witness]; ring

-- On the strictly totally positive test family the reverse ratio is (3t+1)²/(12t).
example {t : ℝ} (ht : 1 ≤ t) : MetaMathlibExt.Matrix.HasPositiveMinors (witness t) ∧
    permanentProduct (witness t) squares / permanentProduct (witness t) doubled =
      (3 * t + 1) ^ 2 / (12 * t) := ⟨witness_pos ht, by rw [(values t).1, (values t).2]⟩

example : permanentProduct (witness 1) squares / permanentProduct (witness 1) doubled = 4 / 3 := by
  rw [(values 1).1, (values 1).2]; norm_num


-- A full permanent versus the product of two diagonal singleton permanents.
private def single (k : Fin 2) : Block 2 := ⟨1, OrderHom.const _ k, OrderHom.const _ k⟩

example (A : Matrix (Fin 2) (Fin 2) ℝ) (h : MetaMathlibExt.Matrix.HasPositiveMinors A) :
    A.permanent / (A 0 0 * A 1 1) ≤ 2 := by
  let P (_ : Fin 1) := full
  have bal : Balanced P single := by intro i; fin_cases i <;> decide
  have pre : ∀ i j, northwest P i j ≤ northwest single i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have e := ratio_le_factorials P single bal pre A h
  have num : permanentProduct A P = A.permanent := by
    unfold permanentProduct; rw [Fintype.prod_unique]; rfl
  have den : permanentProduct A single = A 0 0 * A 1 1 := by
    unfold permanentProduct; rw [Fin.prod_univ_two]; dsimp only [single]
    congr 1 <;> exact permanent_unique _
  rw [num, den] at e; simpa [P, full] using e

end PermanentalRatioTest
