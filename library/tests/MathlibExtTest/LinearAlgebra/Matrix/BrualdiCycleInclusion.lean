/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BrualdiCycleInclusion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Matrix Finset MetaMathlibExt.Matrix

-- A weighted two-cycle: the largest row disc has radius four, but the product
-- condition bounds every eigenvalue in modulus by two (and excludes three).
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 4; 1, 0]
    (3 : ℂ) ∈ Metric.closedBall (A 0 0) (∑ j ∈ univ.erase 0, ‖A 0 j‖) ∧
      ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 2 := by
  intro A
  have irr : IsSupportIrreducible A := IsSupportIrreducible.of_forall_ne_zero (by
    intro i j ne; fin_cases i <;> fin_cases j <;> norm_num [A] at *)
  constructor
  · rw [Metric.mem_closedBall]; norm_num [A, Fin.sum_univ_two, sum_erase_eq_sub, Complex.dist_eq]
  · intro z hz
    obtain ⟨d, c, _, bound⟩ := A.exists_cycle_prod_le_row_radii irr hz
    have size := Fintype.card_le_of_injective _ c.injective
    simp only [Fintype.card_fin] at size
    obtain rfl : d = 0 := by omega
    let e : Fin 2 ≃ Fin 2 := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
    let R (i : Fin 2) := ∑ j ∈ univ.erase i, ‖A i j‖
    have diag (j : Fin 2) : A j j = 0 := by fin_cases j <;> rfl
    change (∏ i : Fin 2, ‖z - A (e i) (e i)‖) ≤ ∏ i : Fin 2, R (e i) at bound
    simp_rw [diag, sub_zero] at bound
    rw [Equiv.prod_comp e R] at bound
    norm_num [R, A, Fin.prod_univ_two, sum_erase_eq_sub, Fin.sum_univ_two] at bound
    nlinarith [norm_nonneg z]

-- When both off-diagonal entries in each row have modulus one, the eigenvalue two
-- needs the full row radii: counting just the single successor edge gives one instead.
example :
    let A : Matrix (Fin 3) (Fin 3) ℂ := of fun i j ↦ if i = j then 0 else 1
    ∃ d : ℕ, ∃ c : Fin (d + 2) ↪ Fin 3,
      (∀ j, A (c j) (c (j + 1)) ≠ 0) ∧
      (∏ j, ‖(2 : ℂ) - A (c j) (c j)‖) > ∏ j, ‖A (c j) (c (j + 1))‖ := by
  intro A
  have irr : IsSupportIrreducible A := IsSupportIrreducible.of_forall_ne_zero (by
    intro i j ne; simp [A, ne])
  have hz : (2 : ℂ) ∈ spectrum ℂ A := mem_spectrum_iff_isRoot_charpoly.mpr (by
    rw [Polynomial.IsRoot.def, eval_charpoly, det_fin_three]
    norm_num [A, scalar_apply, diagonal_apply])
  obtain ⟨d, c, edge, _⟩ := A.exists_cycle_prod_le_row_radii irr hz
  refine ⟨d, c, edge, ?_⟩
  have e (j) : c j ≠ c (j + 1) := by intro h; apply edge j; simp [A, h]
  simp [A, e, one_lt_pow₀]
