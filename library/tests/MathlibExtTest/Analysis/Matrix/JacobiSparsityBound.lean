/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.JacobiSparsityBound
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.JacobiSparsityBound

-- Every row of a positive diagonal matrix contains exactly one nonzero. Thus in this family
-- the row-count factor is one and Jacobi scaling actually minimizes the condition number.
example {n : ℕ} (a d : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) :
    let K := diagonal a
    let J := diagonal (fun i => (Real.sqrt (K i i))⁻¹)
    let B := diagonal d * K * diagonal d
    ‖J * K * J‖ * ‖(J * K * J)⁻¹‖ ≤ ‖B‖ * ‖B⁻¹‖ := by
  intro K J B
  let r (i : Fin n) := (univ.filter fun j => K i j ≠ 0).card
  have hr (i : Fin n) : r i = 1 := by
    have he : (univ.filter fun j => K i j ≠ 0) = {i} := by
      ext j; by_cases h : i = j
      · subst j; simp [K, (ha i).ne']
      · simp [K, diagonal_apply_ne _ h, Ne.symm h]
    simp [r, he]
  have hm : univ.sup r ≤ 1 := Finset.sup_le fun i _ => (hr i).le
  have h := K.jacobi_condition_le_sparsity_mul (PosDef.diagonal ha) d hd
  apply h.trans
  refine mul_le_of_le_one_left (by positivity) ((min_le_left _ _).trans ?_)
  exact_mod_cast hm

-- A star-shaped support: one dense row, three rows of size two. The global count is ten,
-- including all four diagonal entries, so the √nnz factor is strictly smaller than four.
private abbrev L : Matrix (Fin 4) (Fin 3) ℝ := !![1, 1, 1; 1, 0, 0; 0, 1, 0; 0, 0, 1]
private abbrev starMatrix : Matrix (Fin 4) (Fin 4) ℝ := 1 + L * Lᴴ

example (d : Fin 4 → ℝ) (hd : ∀ i, 0 < d i) :
    let J := diagonal (fun i => (Real.sqrt (starMatrix i i))⁻¹)
    let B := diagonal d * starMatrix * diagonal d
    Real.sqrt 10 < 4 ∧ ‖J * starMatrix * J‖ * ‖(J * starMatrix * J)⁻¹‖ ≤
      Real.sqrt 10 * (‖B‖ * ‖B⁻¹‖) := by
  intro J B
  have hK : starMatrix.PosDef := PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose L)
  let r (i : Fin 4) := (univ.filter fun j => starMatrix i j ≠ 0).card
  have hr (i : Fin 4) : r i = ![4, 2, 2, 2] i := by
    have hcount : (∑ j, if starMatrix i j ≠ 0 then 1 else 0 : ℕ) = r i :=
      (sum_boole (R := ℕ) (fun j => starMatrix i j ≠ 0) univ).trans (Nat.cast_id _)
    rw [← hcount]
    have form : starMatrix = !![4, 1, 1, 1; 1, 2, 0, 0; 1, 0, 2, 0; 1, 0, 0, 2] := by
      ext i j
      change (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + (∑ k, L i k * L j k) = _
      fin_cases i <;> fin_cases j <;> norm_num [L, Fin.sum_univ_succ, Matrix.one_apply]
    rw [form]; fin_cases i <;> norm_num [Fin.sum_univ_succ]
  have ht : ∑ i, r i = 10 := by simp [hr, Fin.sum_univ_succ]
  have h := starMatrix.jacobi_condition_le_sparsity_mul hK d hd
  change _ ≤ min ((univ.sup r : ℕ) : ℝ) (Real.sqrt (↑(∑ i, r i) : ℝ)) * (‖B‖ * ‖B⁻¹‖) at h
  rw [ht] at h
  refine ⟨(Real.sqrt_lt' (by norm_num)).mpr (by norm_num), h.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

end MathlibExtTest.Analysis.Matrix.JacobiSparsityBound
