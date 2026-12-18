/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TridiagonalSturm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Sturm counts with singular leading blocks -/

open Matrix Polynomial MathlibExt.Algebra.SturmWanted.Algebra

private abbrev J : Matrix (Fin 3) (Fin 3) ℝ := !![0, -2, 0; -2, 0, 3; 0, 3, 0]

private lemma count (x : ℝ) : (J.charpoly.roots.filter (x < ·)).card =
    signChanges [1, x, x ^ 2 - 4, x * (x ^ 2 - 13)] := by
  have hs : J.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ht : ∀ i j : Fin 3, i.val + 1 < j.val → J i j = 0 := by
    have h : ∀ i j : Fin 3, i.val + 1 < j.val → i = 0 ∧ j = 2 := by decide
    intro i j hij; obtain ⟨rfl, rfl⟩ := h i j hij; rfl
  have he : ∀ i j : Fin 3, i.val + 1 = j.val → J j i ≠ 0 := by
    have h : ∀ i j : Fin 3, i.val + 1 = j.val → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
    intro i j hij; rcases h i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [J]
  rw [sturm_count_eigenvalues_gt J hs ht he]
  let f (k : Fin 4) := ((J.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
    (Fin.castLE (Nat.le_of_lt_succ k.isLt))).charpoly).eval x
  have vals : f = ![1, x, x ^ 2 - 4, x * (x ^ 2 - 13)] := by
    funext k; fin_cases k
    · simp [f, charpoly]
    · simp [f, charpoly, Matrix.det_unique, J, submatrix_apply]
    · simp [f, charpoly, Matrix.det_fin_two, J, submatrix_apply]; ring
    · simp [f, charpoly, Matrix.det_fin_three, J]; ring
  change signChanges (List.ofFn f) = _
  rw [vals]; rfl

-- The threshold is both a full eigenvalue and the root of the first leading minor:
-- the list is [1,0,-4,0], so precisely one eigenvalue is *strictly* greater than zero.
example : (J.charpoly.roots.filter (0 < ·)).card = 1 := by
  rw [count]; norm_num [signChanges, List.filter_cons]

-- The middle leading determinant vanishes: [1,-2,0,18] still has two changes.
example : (J.charpoly.roots.filter ((-2 : ℝ) < ·)).card = 2 := by
  rw [count]; norm_num [signChanges, List.filter_cons]
