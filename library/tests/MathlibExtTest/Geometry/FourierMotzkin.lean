/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FourierMotzkin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExt.Geometry.LinearProgramming

-- At x₀ = 1, the three rows respectively say x₁ ≥ 2, x₁ ≤ 5/2, and 3 ≤ 3.
private def rows : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, -2], ![2, 4], ![3, 0]]

example : ∀ i, rows.mulVec ![1, 2] i ≤ ![-3, 12, 3] i := by
  intro i
  fin_cases i <;> norm_num [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Tightening only the upper row to x₁ ≤ 7/4 makes the two bounds cross.
example (x : Fin 2 → ℚ) (hx : x 0 = 1) : ¬ ∀ i, rows.mulVec x i ≤ ![-3, 9, 3] i := by
  intro h
  have hlo := h 0
  have hhi := h 1
  norm_num [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx] at hlo hhi
  linarith

-- No choice of x₁ can repair a false zero-coefficient row.
example (x : Fin 2 → ℚ) (hx : x 0 = 1) : ¬ ∀ i, rows.mulVec x i ≤ ![-3, 12, 2] i := by
  intro h
  have hz := h 2
  norm_num [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx] at hz

-- Missing lower bounds, missing upper bounds, and no rows at all.
example (A : Matrix (Fin 1) (Fin 1) ℚ) (hA : A 0 0 = 4) :
    A.mulVec (fun _ => -2) 0 ≤ -7 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hA]

example (A : Matrix (Fin 1) (Fin 1) ℚ) (hA : A 0 0 = -3) :
    A.mulVec (fun _ => 2) 0 ≤ -5 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hA]

example (A : Matrix (Fin 0) (Fin 1) ℚ) (b : Fin 0 → ℚ) :
    ∃ x, ∀ i, A.mulVec x i ≤ b i := ⟨fun _ => 0, fun i => i.elim0⟩

-- Client: compute the reduced system for column 1, then lift the point x₀ = 1.
example : ∃ x : Fin 2 → ℚ, x 0 = 1 ∧ ∀ i, rows.mulVec x i ≤ ![-3, 12, 3] i := by
  let b : Fin 3 → ℚ := ![-3, 12, 3]
  let r (i : Fin 3) := b i - ∑ k : {k : Fin 2 // k ≠ 1}, rows i k * 1
  have hr (i : Fin 3) : r i = b i - rows i 0 := by
    have hs : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    dsimp only [r]
    rw [← Finset.sum_subtype (p := fun k : Fin 2 => k ≠ 1)
      (Finset.univ.erase 1) (fun k => by simp) (fun k => rows i k * 1), hs]
    simp
  have hzero (i : Fin 3) : rows i 1 = 0 → 0 ≤ r i := by
    rw [hr]
    fin_cases i <;> norm_num [rows, b]
  have hpair (i k : Fin 3) : rows i 1 < 0 → 0 < rows k 1 →
      r i / rows i 1 ≤ r k / rows k 1 := by
    rw [hr i, hr k]
    fin_cases i <;> fin_cases k <;> norm_num [rows, b]
  obtain ⟨x, hx, hrows⟩ :=
    (exists_coordinate_extension_iff_fourier_motzkin rows b 1 (fun _ => 1)).mpr ⟨hzero, hpair⟩
  exact ⟨x, hx ⟨0, by decide⟩, hrows⟩

end MathlibExt.Geometry.LinearProgramming
