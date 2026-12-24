/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Pfaffian
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset

-- Each of the three matchings has a different monomial; the crossing pair has minus sign.
private lemma two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    pfaffian (n := 1) A = A 0 1 := by
  rw [pfaffian_expand_first (n := 0)]; simp [pfaffian_fin_zero]

example {R : Type*} [CommRing R] (a b c d e f : R) :
    let A : Matrix (Fin 4) (Fin 4) R := !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]
    pfaffian (n := 2) A = a * f - b * e + c * d ∧ A.det = (a * f - b * e + c * d) ^ 2 := by
  intro A
  have value : pfaffian (n := 2) A = a * f - b * e + c * d := by
    rw [pfaffian_expand_first (n := 1), Fin.sum_univ_three]; simp only [two]
    change (-1 : R) ^ 0 * a * f + (-1 : R) ^ 1 * b * e + (-1 : R) ^ 2 * c * d =
      a * f - b * e + c * d
    ring
  refine ⟨value, (det_eq_pfaffian_sq (n := 2) A ?_ ?_).trans (congrArg (· ^ 2) value)⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro i; fin_cases i <;> simp [A]

-- Over a ring with zero divisors, the Pfaffian need not vanish when the determinant does.
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![0, 2; -2, 0]
    pfaffian (n := 1) A = 2 ∧ A.det = 0 := by
  intro A; have val := two A
  have eq := det_eq_pfaffian_sq (n := 1) A (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
    (by intro i; fin_cases i <;> simp [A])
  refine ⟨val, ?_⟩; rw [eq, val]; decide

-- In characteristic two, skew symmetry without the zero diagonal is insufficient.
example :
    let A := (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    Aᵀ = -A ∧ A.det ≠ (pfaffian (n := 1) A) ^ 2 := by
  intro A; constructor
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [two]; decide

example {R : Type*} [CommRing R] (A : Matrix (Fin 0) (Fin 0) R) :
    pfaffian (n := 0) A = 1 := pfaffian_fin_zero A
