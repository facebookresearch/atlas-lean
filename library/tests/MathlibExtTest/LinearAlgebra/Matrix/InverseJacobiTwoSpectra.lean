/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.InverseJacobiTwoSpectra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of endpoint reconstruction for finite Jacobi matrices -/

open Matrix Polynomial Finset

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private abbrev J : M := !![0, 3, 0; 3, 0, 4; 0, 4, 0]
private abbrev a : Fin 2 → ℝ := ![-3, 3]
private abbrev b : Fin 3 → ℝ := ![-5, 0, 5]

-- The two spectra distinguish the order of the edges 3,4. Checking this uses the
-- uniqueness, both characteristic polynomials, and positivity (not just their squares).
example (K : M) (hs : K.IsSymm) (hz : K 0 2 = 0) (h₁ : 0 < K 1 0) (h₂ : 0 < K 2 1)
    (hk : K.charpoly = ∏ i, (X - C (b i)))
    (hl : (K.submatrix Fin.castSucc Fin.castSucc).charpoly = ∏ i, (X - C (a i))) : K = J := by
  have hint : ∀ i : Fin 2, b i.castSucc < a i ∧ a i < b i.succ := by
    intro i; fin_cases i <;> norm_num [a, b]
  have far : ∀ i j : Fin 3, i.val + 1 < j.val → i = 0 ∧ j = 2 := by decide
  apply (existsUnique_jacobi_of_strict_interlacing a b hint).unique
  · refine ⟨hs, ?_, ?_, hk, hl⟩
    · intro i j h; obtain ⟨rfl, rfl⟩ := far i j h; exact hz
    · intro i; fin_cases i <;> assumption
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j h; obtain ⟨rfl, rfl⟩ := far i j h; rfl
    · intro i; fin_cases i <;> norm_num [J]
    · rw [charpoly, det_fin_three]; simp [J, b, Fin.prod_univ_three, map_ofNat]; ring
    · rw [charpoly, det_fin_two]; simp [J, a, submatrix_apply, Fin.prod_univ_two, map_ofNat]; ring

-- The theorem includes a one-by-one matrix with no subdiagonal and no smaller eigenvalues.
example (r : ℝ) : ∃ J : Matrix (Fin 1) (Fin 1) ℝ, J.IsSymm ∧ J.charpoly = X - C r := by
  obtain ⟨J, h, _⟩ := existsUnique_jacobi_of_strict_interlacing (n := 0) (fun i ↦ Fin.elim0 i)
    (fun _ ↦ r) (fun i ↦ Fin.elim0 i)
  exact ⟨J, h.1, by simpa using h.2.2.2.1⟩
