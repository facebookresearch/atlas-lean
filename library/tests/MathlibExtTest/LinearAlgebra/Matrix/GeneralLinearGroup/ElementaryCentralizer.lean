/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementaryCentralizer

/-! # Tests for the centralizer of the elementary subgroup -/

namespace MathlibExtTest.ElementaryCentralizer

open Matrix Matrix.GeneralLinearGroup

private abbrev Coeff := Matrix (Fin 2) (Fin 2) ℤ

private def e00 : Coeff := Matrix.single 0 0 1

private def u : Coeffˣ where
  val := 1 + Matrix.single 0 1 1
  inv := 1 + Matrix.single 0 1 (-1)
  val_inv := by
    simp [mul_add, add_mul, Matrix.single_mul_single_of_ne _ _ _ _
      (show (1 : Fin 2) ≠ 0 by decide), ← Matrix.single_neg]
  inv_val := by
    simp [mul_add, add_mul, Matrix.single_mul_single_of_ne _ _ _ _
      (show (1 : Fin 2) ≠ 0 by decide), ← Matrix.single_neg]

private theorem noncommute : ¬ Commute (u : Coeff) e00 := by
  intro h
  have h01 := congrArg (fun m : Coeff => m 0 1) h.eq
  exact (show ((u : Coeff) * e00) 0 1 ≠ (e00 * (u : Coeff)) 0 1 by decide) h01

/-- The identity is a central scalar even with noncommutative coefficients. -/
example : (1 : GL (Fin 2) Coeff) ∈
    Subgroup.centralizer (elementarySubgroup (Fin 2) Coeff : Set (GL (Fin 2) Coeff)) := by
  apply (mem_centralizer_elementarySubgroup_iff _).mpr
  exact ⟨1, fun a => by simp [Commute, SemiconjBy], by simp⟩

/-- This invertible scalar fails to commute with the actual elementary unit `E₀₁(e₀₀)`. -/
private theorem rankTwo_noncommute :
    ¬ Commute (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u)
      (elementary (0 : Fin 2) 1 (by decide) e00) := by
  intro h
  have hm := congrArg (fun x : GL (Fin 2) Coeff => (x : Matrix (Fin 2) (Fin 2) Coeff)) h.eq
  change Matrix.scalar (Fin 2) (u : Coeff) * (1 + Matrix.single 0 1 e00) =
    (1 + Matrix.single 0 1 e00) * Matrix.scalar (Fin 2) (u : Coeff) at hm
  have hs : Matrix.scalar (Fin 2) (u : Coeff) * Matrix.single 0 1 e00 =
      Matrix.single 0 1 e00 * Matrix.scalar (Fin 2) (u : Coeff) :=
    add_left_cancel (by simpa only [mul_add, add_mul, mul_one, one_mul] using hm)
  apply noncommute
  change (u : Coeff) * e00 = e00 * (u : Coeff)
  simpa only [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
    congrArg (fun m : Matrix (Fin 2) (Fin 2) Coeff => m 0 1) hs

example : Units.map (Matrix.scalar (Fin 2)).toMonoidHom u ∉
    Subgroup.centralizer (elementarySubgroup (Fin 2) Coeff : Set (GL (Fin 2) Coeff)) := by
  intro h
  exact rankTwo_noncommute (Subgroup.mem_centralizer_iff.mp h _
    (elementary_mem_elementarySubgroup 0 1 (by decide) e00)).symm

/-- In rank one there are no generators: the same noncentral scalar unit centralizes `E`
but cannot be represented by a central coefficient. -/
example : ∃ g : GL (Fin 1) Coeff,
    g ∈ Subgroup.centralizer (elementarySubgroup (Fin 1) Coeff : Set (GL (Fin 1) Coeff)) ∧
      ¬ ∃ v : Coeffˣ, (∀ a : Coeff, Commute (v : Coeff) a) ∧
        (g : Matrix (Fin 1) (Fin 1) Coeff) = Matrix.scalar (Fin 1) (v : Coeff) := by
  refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom u, ?_, ?_⟩
  · have hempty : elementarySet (Fin 1) Coeff = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨i, j, hij, a, he⟩
      exact hij (Subsingleton.elim i j)
    rw [elementarySubgroup, hempty, Subgroup.closure_empty, Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Subgroup.mem_bot.mp hx, one_mul, mul_one]
  · rintro ⟨v, hv, he⟩
    change Matrix.scalar (Fin 1) (u : Coeff) = Matrix.scalar (Fin 1) (v : Coeff) at he
    have huv : (u : Coeff) = (v : Coeff) := by
      simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
        congrArg (fun m : Matrix (Fin 1) (Fin 1) Coeff => m 0 0) he
    exact noncommute (huv.symm ▸ hv e00)

end MathlibExtTest.ElementaryCentralizer
