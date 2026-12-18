/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SymmetricFactors
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for the symmetric symmetrizer and product factorization -/

open Matrix

private abbrev N : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]

-- In characteristic two the intertwining equation forces the top-left entry of G to
-- vanish. Invertibility then forces its off-diagonal entry to be the nonzero element.
example : ∃ G : Matrix (Fin 2) (Fin 2) (ZMod 2), G.IsSymm ∧ IsUnit G ∧ G * N = Nᵀ * G ∧
    G 0 0 = 0 ∧ G 0 1 = 1 := by
  obtain ⟨G, hs, hu, eq⟩ := exists_isSymm_isUnit_intertwiner_transpose N
  have h₀ : G 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) eq
    simpa [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, N] using h
  have hn : G 0 1 ≠ 0 := by
    intro h
    have nd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp hu)
    exact nd (by simp [det_fin_two, h₀, h])
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact ⟨G, hs, hu, eq, h₀, one _ hn⟩

-- Two equal nilpotent blocks are not cyclic. Their symmetric second factor must be singular.
private abbrev D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) := fromBlocks N 0 0 N

example : ∃ S T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2),
    S.IsSymm ∧ IsUnit S ∧ T.IsSymm ∧ ¬IsUnit T ∧ D = S * T := by
  obtain ⟨S, T, hs, hu, ht, eq⟩ := exists_mul_isSymm_isUnit_left D
  refine ⟨S, T, hs, hu, ht, ?_, eq⟩
  intro hut
  have hz := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp (eq ▸ hu.mul hut))
  exact hz (by simp [D, Matrix.det_fromBlocks_zero₂₁, N, det_fin_two])

-- A nonsymmetric rational matrix with characteristic polynomial X² + 2 needs no
-- field extension. As its determinant is nonzero, the second symmetric factor is also a unit.
private abbrev A : Matrix (Fin 2) (Fin 2) ℚ := !![0, -2; 1, 0]

example : ∃ S T : Matrix (Fin 2) (Fin 2) ℚ, IsUnit S ∧ S.IsSymm ∧ IsUnit T ∧ T.IsSymm ∧
    A = S * T := by
  obtain ⟨S, T, hs, hu, ht, eq⟩ := exists_mul_isSymm_isUnit_left A
  have nd : S.det * T.det ≠ 0 := by rw [← det_mul, ← eq]; norm_num [A, det_fin_two]
  exact ⟨S, T, hu, hs, (Matrix.isUnit_iff_isUnit_det T).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul nd)), ht, eq⟩
