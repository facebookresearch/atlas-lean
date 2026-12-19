/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RothRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the two-unknown rank criterion -/

open Matrix

private abbrev A : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]
private abbrev B : Matrix (Fin 1) (Fin 2) ℚ := !![1, 0]

-- Both diagonal blocks are rectangular. The two unknowns control different entries:
-- the upper-right and lower-left entries of C are arbitrary but the lower-right must vanish.
example (a b c d : ℚ) : (fromBlocks A !![a, b; c, d] 0 B).rank = A.rank + B.rank ↔ d = 0 := by
  rw [← exists_mul_sub_mul_eq_iff_rank_fromBlocks]; constructor
  · rintro ⟨X, Y, heq⟩
    have hd := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℚ ↦ Z 1 1) heq
    simpa [A, B, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_one] using hd.symm
  · rintro rfl
    refine ⟨!![a, b], !![0; -c], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]

-- A nonzero scalar right-hand side cannot be a commutator of the identity. In characteristic
-- two the two-unknown criterion instead produces solutions with unequal unknowns.
example : let I : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    (fromBlocks I I 0 I).rank = I.rank + I.rank ∧
      ∃ X Y : Matrix (Fin 1) (Fin 1) (ZMod 2), I * X - Y * I = I ∧ X ≠ Y := by
  intro I
  have hr : (fromBlocks I I 0 I).rank = I.rank + I.rank :=
    (exists_mul_sub_mul_eq_iff_rank_fromBlocks I I I).mp ⟨1, 0, by simp [I]⟩
  obtain ⟨X, Y, h⟩ := (exists_mul_sub_mul_eq_iff_rank_fromBlocks I I I).mpr hr
  refine ⟨hr, X, Y, h, ?_⟩
  rintro rfl; simp [I] at h
