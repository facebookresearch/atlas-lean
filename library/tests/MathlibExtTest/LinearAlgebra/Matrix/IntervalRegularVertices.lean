/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.IntervalRegularVertices
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Signed vertices can all be negative, and nonvanishing alone does not suffice -/

open Matrix

namespace IntervalRegularVerticesTest

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private abbrev A : M := !![0, 3; 4, 0]
private abbrev D : M := !![1, 1; 1, 1]

-- All four entries vary. A common negative sign suffices even though the midpoint diagonal is zero.
example (B : M) (hB : ∀ i j, |B i j - A i j| ≤ 1) : B.det ≠ 0 := by
  have hD : ∀ i j, 0 ≤ D i j := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [D]
  refine (interval_regular_iff_signed_vertex_det A D hD).mpr ?_ B ?_
  · refine ⟨-1, by norm_num, ?_⟩; intro y z hy hz
    have sign {a : ℝ} (ha : |a| = 1) : a = 1 ∨ a = -1 := (abs_eq (by norm_num)).mp ha
    rw [det_fin_two]; simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    rcases sign (hy 0) with a | a <;> rcases sign (hy 1) with b | b <;>
      rcases sign (hz 0) with c | c <;> rcases sign (hz 1) with d | d <;>
      norm_num [A, D, a, b, c, d]
  · intro i j; fin_cases i <;> fin_cases j <;> apply hB

-- Upper triangular members with two independently uncertain diagonal entries. Every signed
-- vertex is invertible, but the midpoint is singular: their signs cannot all agree.
-- So nonzero signed-vertex determinants alone do not give regularity (compare Rohn's
-- comment on (xxxi)-(xxxii), §6.3, pp. 509-510).
private abbrev C : M := !![0, 2; 0, 0]

example : (∀ y z : Fin 2 → ℝ, (∀ i, |y i| = 1) → (∀ i, |z i| = 1) →
    (C - diagonal y * (1 : M) * diagonal z).det ≠ 0) ∧
    ¬ (∃ s : ℝ, |s| = 1 ∧ ∀ y z : Fin 2 → ℝ, (∀ i, |y i| = 1) → (∀ i, |z i| = 1) →
      0 < s * (C - diagonal y * (1 : M) * diagonal z).det) := by
  constructor
  · intro y z hy hz
    have ny (i) : y i ≠ 0 := by intro e; simpa [e] using hy i
    have nz (i) : z i ≠ 0 := by intro e; simpa [e] using hz i
    rw [mul_one, diagonal_mul_diagonal, det_fin_two]; simp [C, diagonal, ny, nz]
  · intro h
    have rad (i j : Fin 2) : (0 : ℝ) ≤ (1 : M) i j := by simp [Matrix.one_apply]; positivity
    have ns := (interval_regular_iff_signed_vertex_det C 1 rad).mpr h C (by simp)
    exact ns (by norm_num [C, det_fin_two])

end IntervalRegularVerticesTest
