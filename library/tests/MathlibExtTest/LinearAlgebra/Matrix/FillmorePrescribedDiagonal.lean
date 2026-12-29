/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FillmorePrescribedDiagonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix Polynomial

-- Over the two-element field, prescribe two ones on a fixed rank-one square-zero orbit.
example : let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.single 0 1 1
    ∃ P : GeneralLinearGroup (Fin 3) (ZMod 2),
      let B := P.val * A * (P⁻¹).val
      B.diag = ![1, 1, 0] ∧ B ^ 2 = 0 := by
  intro A
  have hn (c : ZMod 2) : A ≠ c • 1 := by
    intro h
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 2) => M 0 1) h
    simp [A] at this
  obtain ⟨P, hP⟩ := (exists_diag_units_conj_iff_of_nonscalar A hn ![1, 1, 0]).mpr (by
    norm_num [A, Matrix.trace, Fin.sum_univ_succ]
    exact CharTwo.two_eq_zero)
  refine ⟨P, hP, ?_⟩
  have hA : A * A = 0 := by simp [A]
  change (P.val * A * (P⁻¹).val) ^ 2 = 0
  rw [sq]
  calc
    _ = P.val * (A * ((P⁻¹).val * P.val) * A) * (P⁻¹).val := by simp only [mul_assoc]
    _ = 0 := by simp [hA]

-- A rational matrix with no rational eigenvalues still realizes the prescribed ordered pair.
example (u : ℚ) : let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
    ¬ A.charpoly.Splits ∧ ∃ P : GeneralLinearGroup (Fin 2) ℚ,
      (P.val * A * (P⁻¹).val).diag = ![u, -u] := by
  intro A
  have htr : A.trace = 0 := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
  have hc : A.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two, htr]; norm_num [A, Matrix.det_fin_two]
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by simp))
    rw [hc] at hr
    simp only [eval_add, eval_pow, eval_X, eval_one] at hr
    nlinarith [sq_nonneg r]
  · apply (exists_diag_units_conj_iff_of_nonscalar A _ ![u, -u]).mpr
    · rw [Fin.sum_univ_two, htr]; simp
    · intro c he
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) he
      norm_num [A, Matrix.smul_apply] at h

-- Nonscalarity matters even if the trace condition holds in the field.
example : (∑ _ : Fin 2, (0 : ZMod 2)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace ∧
    ¬ ∃ P : GeneralLinearGroup (Fin 2) (ZMod 2),
      (P.val * 1 * (P⁻¹).val).diag = (fun _ => 0) := by
  constructor
  · norm_num [Matrix.trace, Fin.sum_univ_two]
    exact CharTwo.two_eq_zero.symm
  · rintro ⟨P, h⟩
    have := congrFun h 0
    simp at this

-- A diagonal nonscalar starting matrix with two repeated eigenvalues, on a non-Fin index.
-- The requested entries need not be eigenvalues; similarity preserves idempotence.
example : let f (i : Bool × Bool) : ℚ := if i.1 then 1 else 0
    let d (i : Bool × Bool) : ℚ := if i.1 then (if i.2 then 7 else -3) else (if i.2 then 4 else -6)
    let A := Matrix.diagonal f
    ∃ P : GeneralLinearGroup (Bool × Bool) ℚ, let B := P.val * A * (P⁻¹).val
      B.diag = d ∧ B * B = B := by
  intro f d A
  have hn (c : ℚ) : A ≠ c • 1 := by
    intro h
    have he (i : Bool × Bool) := congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) ℚ => M i i) h
    have h₀ : (0 : ℚ) = c := by simpa [A, f] using he (false, false)
    have h₁ : (1 : ℚ) = c := by simpa [A, f] using he (true, true)
    linarith
  obtain ⟨P, hP⟩ := (exists_diag_units_conj_iff_of_nonscalar A hn d).mpr (by
    change (∑ i, d i) = ∑ i, Matrix.diagonal f i i
    simp only [Matrix.diagonal_apply_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [d, f])
  have hA : A * A = A := by
    rw [show A = Matrix.diagonal f from rfl, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; cases h : i.1 <;> simp [f, h]
  refine ⟨P, hP, ?_⟩
  calc
    _ = P.val * (A * ((P⁻¹).val * P.val) * A) * (P⁻¹).val := by simp only [mul_assoc]
    _ = _ := by simp [hA]
