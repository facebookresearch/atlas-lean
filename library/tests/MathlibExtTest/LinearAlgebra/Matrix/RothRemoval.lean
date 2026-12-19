/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RothRemoval
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Roth removal with overlapping spectra and unequal block sizes -/

open Matrix

-- Both diagonal blocks have only eigenvalue zero. For an arbitrary rational 1-by-2
-- off-diagonal row, the second entry is free but the first cannot be removed unless zero.
example (c d : ℚ) : let A : Matrix (Fin 1) (Fin 1) ℚ := 0
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℚ := !![c, d]
    IsConj (fromBlocks A C 0 B) (fromBlocks A 0 0 B) ↔ c = 0 := by
  intro A B C; rw [← exists_mul_sub_mul_eq_iff_isConj_fromBlocks]; constructor
  · rintro ⟨X, hx⟩
    have e := congrArg (fun Y : Matrix (Fin 1) (Fin 2) ℚ ↦ Y 0 0) hx
    simpa [A, B, C, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one] using e.symm
  · rintro rfl
    refine ⟨!![-d, 0], ?_⟩; ext i j; fin_cases i; fin_cases j <;>
      simp [A, B, C]

-- In characteristic two an unrestricted conjugator need not have an invertible bottom
-- block. The swap composed with a shear still removes a nonzero C from two equal blocks.
private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 2)
private abbrev N : M := !![0, 1; 0, 0]
private abbrev S : M := !![1, 0; 0, 0]

example : ∃ X : M, N * X - X * N = N ∧ X 0 0 + X 1 1 = 1 := by
  let P := fromBlocks (0 : M) (1 : M) (1 : M) S
  let Q := fromBlocks (-S) (1 : M) (1 : M) (0 : M)
  have pq : P * Q = 1 := by decide
  have qp : Q * P = 1 := by decide
  have sim : IsConj (fromBlocks N N 0 N) (fromBlocks N 0 0 N) := by
    refine ⟨⟨P, Q, pq, qp⟩, ?_⟩; change P * _ = _ * P
    decide
  obtain ⟨X, hX⟩ := (exists_mul_sub_mul_eq_iff_isConj_fromBlocks N N N).mpr sim
  refine ⟨X, hX, ?_⟩
  have ht := congrArg (fun Y : M ↦ Y 0 1) hX
  have e : X 1 1 - X 0 0 = 1 := by
    simpa [N, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] using ht
  revert e; generalize X 0 0 = a; generalize X 1 1 = b
  exact (by decide : ∀ a b : ZMod 2, b - a = 1 → a + b = 1) a b
