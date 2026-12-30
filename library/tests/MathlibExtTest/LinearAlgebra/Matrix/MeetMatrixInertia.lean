/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MeetMatrixInertia
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Meet matrices on the four-element diamond

In the order `00, 10, 01, 11`, the data `(2, 1, 5, t)` have Möbius weights
`(2, -1, 3, t - 4)`. Moving the top value from `4` to `1` exchanges a zero eigenvalue for a
negative one. Congruence preserves the sign counts, but not the spectrum: at `4` the sum of
the eigenvalues is `12` while the sum of the weights is `4`.
-/

namespace MeetInertia.Examples

open Matrix Matrix.MeetMatrix Finset

local instance : LocallyFiniteOrder Bool := Fintype.toLocallyFiniteOrder

private def table {α : Type*} (a b c d : α) : Bool × Bool → α
  | (false, false) => a
  | (true, false) => b
  | (false, true) => c
  | (true, true) => d

private abbrev f (t : ℝ) := table 2 1 5 t

private def points : Fin 4 ≃ Bool × Bool where
  toFun := ![(false, false), (true, false), (false, true), (true, true)]
  invFun := table 0 1 2 3
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

-- These tests are not chain examples: the atoms are incomparable.
example : ¬ (true, false) ≤ (false, true) ∧ ¬ (false, true) ≤ (true, false) := by decide

private lemma mu_false_true : IncidenceAlgebra.mu ℝ false true = -1 := by
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by decide : false ≠ true)]
  have h : Ico false true = {false} := by decide
  simp [h]

-- Compute the transform from the product Möbius function, not from the determinant or inertia.
private lemma diamond_weight (t : ℝ) : mobiusWeight (f t) = table 2 (-1) 3 (t - 4) := by
  funext ⟨a, b⟩
  have h : ¬ true ≤ false := by decide
  cases a <;> cases b <;>
    norm_num [mobiusWeight, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      ← IncidenceAlgebra.mu_prod_mu, IncidenceAlgebra.prod_apply, mu_false_true, Prod.le_def, h,
      f, table]
  ring

example : mobiusWeight (f 4) = table 2 (-1) 3 0 ∧ mobiusWeight (f 1) = table 2 (-1) 3 (-3) := by
  norm_num [diamond_weight]

-- Independent check of every entry and all four leading principal minors.
private lemma diamond_matrix (t : ℝ) :
    (ofFunction (f t)).submatrix points points =
      !![2, 2, 2, 2; 2, 1, 2, 1; 2, 2, 5, 5; 2, 1, 5, t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

example (t : ℝ) :
    let M := (ofFunction (f t)).submatrix points points
    M 0 0 = 2 ∧ (M.submatrix ![0, 1] ![0, 1]).det = -2 ∧
      (M.submatrix ![0, 1, 2] ![0, 1, 2]).det = -6 := by
  dsimp only
  rw [diamond_matrix, Matrix.det_fin_two, Matrix.det_fin_three]
  norm_num [Matrix.submatrix_apply]

private lemma diamond_det (t : ℝ) : (ofFunction (f t)).det = -6 * (t - 4) := by
  rw [← Matrix.det_submatrix_equiv_self points, diamond_matrix, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def]
  ring

example : (ofFunction (f 4)).det = 0 ∧ (ofFunction (f 1)).det = 18 := by norm_num [diamond_det]

-- Use all three conclusions of the public factorization with the explicit weights.
example (t : ℝ) :
    let E : Matrix (Bool × Bool) (Bool × Bool) ℝ := fun x u ↦ if u ≤ x then 1 else 0
    ofFunction (f t) = E * diagonal (table 2 (-1) 3 (t - 4)) * E.transpose ∧ E.det = 1 ∧
      (ofFunction (f t)).det = ∏ u, table 2 (-1) 3 (t - 4) u := by
  simpa only [IncidenceAlgebra.zeta_apply, diamond_weight] using factorization_det (f t)

-- Recompute the same two determinants using only the public product formula.
example : (ofFunction (f 4)).det = 0 ∧ (ofFunction (f 1)).det = 18 := by
  rw [(factorization_det (f 4)).2.2, (factorization_det (f 1)).2.2]
  norm_num [diamond_weight, Fintype.prod_prod_type, Fintype.prod_bool, table]

private lemma diamond_hermitian (t : ℝ) : (ofFunction (f t)).IsHermitian := by
  ext x y
  simp [ofFunction, conjTranspose_apply, inf_comm]

private lemma diamond_univ : (univ : Finset (Bool × Bool)) =
    {(false, false), (true, false), (false, true), (true, true)} := by decide

private def hasInertia (t : ℝ) (pos neg nullity : ℕ) : Prop :=
  let l := (diamond_hermitian t).eigenvalues
  (univ.filter (fun p => 0 < l p)).card = pos ∧ (univ.filter (fun p => l p < 0)).card = neg ∧
    (univ.filter (fun p => l p = 0)).card = nullity

example : hasInertia 4 2 1 1 := by
  obtain ⟨hp, hn, hz⟩ := inertia (f 4)
  unfold hasInertia
  dsimp only
  rw [hp, hn, hz, diamond_weight]
  norm_num [diamond_univ, Finset.filter_insert, Finset.filter_singleton, table]

example : hasInertia 1 2 2 0 := by
  obtain ⟨hp, hn, hz⟩ := inertia (f 1)
  unfold hasInertia
  dsimp only
  rw [hp, hn, hz, diamond_weight]
  norm_num [diamond_univ, Finset.filter_insert, Finset.filter_singleton, table]

-- The vector e₁₀ − e₀₀ has a negative quadratic value whatever the top entry is.
private lemma diamond_negative_direction (t : ℝ) :
    let x := table (-1 : ℝ) 1 0 0
    x ⬝ᵥ (ofFunction (f t)).mulVec x = -1 := by
  norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    ofFunction, f, table, Prod.inf_def]

private lemma diamond_not_posSemidef (t : ℝ) : ¬ (ofFunction (f t)).PosSemidef := by
  intro h
  have hn := h.dotProduct_mulVec_nonneg (table (-1 : ℝ) 1 0 0)
  have hx := diamond_negative_direction t
  dsimp only at hx
  norm_num [star_trivial, hx] at hn

example {t : ℝ} (ht : 0 < t) : (∀ p, 0 < f t p) ∧ ¬ (ofFunction (f t)).PosSemidef := by
  refine ⟨?_, diamond_not_posSemidef t⟩
  rintro ⟨a, b⟩
  cases a <;> cases b <;> norm_num [f, table, ht]

private lemma diamond_trace_and_weight_sum :
    (ofFunction (f 4)).trace = 12 ∧ ∑ p, mobiusWeight (f 4) p = 4 := by
  rw [diamond_weight]
  norm_num [Matrix.trace, Matrix.diag, ofFunction, Fintype.sum_prod_type, Fintype.sum_bool, f,
    table]

-- The trace excludes even a permuted equality between the eigenvalues and the weights.
private lemma diamond_eigenvalues_not_weights (e : (Bool × Bool) ≃ (Bool × Bool)) :
    ¬ ∀ p, (diamond_hermitian 4).eigenvalues p = mobiusWeight (f 4) (e p) := by
  intro he
  have hsum := (diamond_hermitian 4).trace_eq_sum_eigenvalues
  change (ofFunction (f 4)).trace = ∑ p, (diamond_hermitian 4).eigenvalues p at hsum
  simp only [he, e.sum_comp] at hsum
  linarith [diamond_trace_and_weight_sum.1, diamond_trace_and_weight_sum.2]

-- The empty determinant is the empty product, and all sign counts vanish.
local instance : LocallyFiniteOrder PEmpty.{1} := Fintype.toLocallyFiniteOrder

example (g : PEmpty.{1} → ℝ) (h : (ofFunction g).IsHermitian) :
    (ofFunction g).det = 1 ∧ (univ.filter (fun p => 0 < h.eigenvalues p)).card = 0 ∧
    (univ.filter (fun p => h.eigenvalues p < 0)).card = 0 ∧
    (univ.filter (fun p => h.eigenvalues p = 0)).card = 0 := by
  obtain ⟨hp, hn, hz⟩ := inertia g
  rw [(factorization_det g).2.2, hp, hn, hz]
  simp

end MeetInertia.Examples
