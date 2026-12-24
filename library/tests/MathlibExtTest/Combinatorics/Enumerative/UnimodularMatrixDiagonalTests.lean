/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.UnimodularMatrixDiagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Tests for generalized diagonals specified by a unimodular matrix -/

namespace MathlibExtTest.Combinatorics.Enumerative.UnimodularMatrixDiagonal

open WantedExt.Combinatorics.UnimodularMatrixDiagonalWanted

-- The coefficient formula at one exponent vector.
example {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) ℤ) (hMdet : M.det = 1 ∨ M.det = -1)
    (hMnonneg : ∀ i j, 0 ≤ M i j) (H : MvPowerSeries (Fin d ⊕ Unit) ℂ) (r : Fin d → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm r) (mDiagonal hd M hMdet hMnonneg H).1 =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun i => ((M.mulVec fun j => (r j : ℤ)) i).toNat)
          (fun _ : Unit => ((M.mulVec fun j => (r j : ℤ)) (lastIdx hd)).toNat))) H :=
  (mDiagonal hd M hMdet hMnonneg H).2 r

/-! ### One variable and the identity matrix: the ordinary diagonal -/

private def identity₁ : Matrix (Fin 1) (Fin 1) ℤ := !![1]

private theorem identity₁_det : identity₁.det = 1 ∨ identity₁.det = -1 :=
  Or.inl (by simp [identity₁])

private theorem identity₁_nonneg : ∀ i j, 0 ≤ identity₁ i j := by
  intro i j
  fin_cases i
  fin_cases j
  simp [identity₁]

-- The series `x y`.
private noncomputable def xy : MvPowerSeries (Fin 1 ⊕ Unit) ℂ :=
  MvPowerSeries.X (Sum.inl 0) * MvPowerSeries.X (Sum.inr ())

-- For `d = 1` and `M = (1)`, the coefficient at `xʳ` is the coefficient of `H` at `xʳ yʳ`.
private theorem identity₁_target (r : Fin 1 → ℕ) :
    Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun i => ((identity₁.mulVec fun j => (r j : ℤ)) i).toNat)
          (fun _ : Unit => ((identity₁.mulVec fun j => (r j : ℤ)) (lastIdx le_rfl)).toNat)) =
      Finsupp.single (Sum.inl 0) (r 0) + Finsupp.single (Sum.inr ()) (r 0) := by
  ext x
  rcases x with i | u
  · fin_cases i
    simp [identity₁, lastIdx, Matrix.mulVec, dotProduct]
  · simp [identity₁, lastIdx, Matrix.mulVec, dotProduct]

-- The diagonal of `x y` has coefficient `1` at `x`.
example : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
    (mDiagonal le_rfl identity₁ identity₁_det identity₁_nonneg xy).1 = 1 := by
  rw [(mDiagonal le_rfl identity₁ identity₁_det identity₁_nonneg xy).2, identity₁_target, xy,
    MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.coeff_monomial_same]

-- The diagonal of `x y` has coefficient `0` at `x²`, since `H` has no term `x² y²`.
example : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => 2)
    (mDiagonal le_rfl identity₁ identity₁_det identity₁_nonneg xy).1 = 0 := by
  rw [(mDiagonal le_rfl identity₁ identity₁_det identity₁_nonneg xy).2, identity₁_target, xy,
    MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.coeff_monomial, ite_eq_right_iff]
  intro h
  have := congrArg (fun f => f (Sum.inl 0)) h
  simp at this

/-! ### Two variables and an upper triangular matrix -/

private def upper₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

private theorem upper₂_det : upper₂.det = 1 ∨ upper₂.det = -1 :=
  Or.inl (by simp [upper₂, Matrix.det_fin_two])

private theorem upper₂_nonneg : ∀ i j, 0 ≤ upper₂ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper₂]

-- For `M = [[1, 1], [0, 1]]`, the coefficient at `x₁² x₂` is the coefficient of `H` at
-- `x₁³ x₂ y`, since `M (2, 1) = (3, 1)`.
example (H : MvPowerSeries (Fin 2 ⊕ Unit) ℂ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![2, 1])
        (mDiagonal (by norm_num) upper₂ upper₂_det upper₂_nonneg H).1 =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim ![3, 1] fun _ => 1)) H := by
  rw [(mDiagonal _ upper₂ upper₂_det upper₂_nonneg H).2]
  congr 2
  ext x
  rcases x with i | u
  · fin_cases i <;> simp [upper₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [upper₂, lastIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end MathlibExtTest.Combinatorics.Enumerative.UnimodularMatrixDiagonal
