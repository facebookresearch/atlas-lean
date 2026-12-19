/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SingularUnitModulusMinor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for singular three-by-three unit-modulus matrices -/

open Complex Matrix

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

-- The first two columns differ by the nonreal phase i. The third column is constant,
-- and the first entries of the rows are pairwise different, so no two rows are proportional.
private def exampleMatrix : M := !![1, I, 1; I, -1, 1; -1, -I, 1]

private lemma unitEntries (i j : Fin 3) : ‖exampleMatrix i j‖ = 1 := by
  fin_cases i <;> fin_cases j <;> simp [exampleMatrix]

example : exampleMatrix.det = 0 ∧
    ¬ ∃ i j : Fin 3, i ≠ j ∧ ∃ z : ℂ, ∀ k, exampleMatrix i k = z * exampleMatrix j k := by
  constructor
  · apply (det_fin_three_eq_zero_iff_proportional_of_norm_one _ unitEntries).mpr
    right; refine ⟨1, 0, by decide, I, norm_I, ?_⟩
    intro k; fin_cases k <;> simp [exampleMatrix]
  · rintro ⟨i, j, hij, z, h⟩
    have hlast (r : Fin 3) : exampleMatrix r 2 = 1 := by fin_cases r <;> rfl
    have hz : z = 1 := by simpa only [hlast, mul_one] using (h 2).symm
    have hfirst := h 0
    rw [hz, one_mul] at hfirst
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | norm_num [exampleMatrix, Complex.ext_iff] at hfirst

-- For a nonsingular example the criterion rules out both kinds of proportionality.
example : let A : M := !![1, 1, 1; 1, I, 1; 1, 1, -I]
    ¬ ((∃ i j : Fin 3, i ≠ j ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k, A i k = z * A j k) ∨
       ∃ i j : Fin 3, i ≠ j ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k, A k i = z * A k j) := by
  intro A h
  have hz := (det_fin_three_eq_zero_iff_proportional_of_norm_one A (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A])).mpr h
  norm_num [A, det_fin_three, Complex.ext_iff] at hz
