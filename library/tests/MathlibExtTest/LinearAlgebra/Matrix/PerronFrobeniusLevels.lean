/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusLevels
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Perron–Frobenius levels

The factors of the levels of a unipotent matrix are at most one, a matrix with the single entry two
has the factor two, and its powers do not grow polynomially.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.PerronFrobeniusLevels

open _root_.Matrix

-- The powers of the matrix with rows `(1, 1)` and `(0, 1)` grow linearly.
example {r : Fin 2 → ℕ} {p : ℕ → ℝ} {u w : Fin 2 → ℝ}
    (h : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℕ).PerronFrobeniusLevels r p u w) (x : Fin 2) :
    p (r x) ≤ 1 := by
  refine h.exists_pow_apply_le_iff.mp ⟨1, 1, fun m i j => ?_⟩ x
  have hm : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℕ) ^ m = !![1, m; 0, 1] := by
    induction m with
    | zero => simp [Matrix.one_fin_two]
    | succ m ih => rw [pow_succ, ih]; simp [add_comm]
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp

-- The factor of the matrix with the single entry two is two.
private theorem factor_two {r : Fin 1 → ℕ} {p : ℕ → ℝ} {u w : Fin 1 → ℝ}
    (h : (!![2] : Matrix (Fin 1) (Fin 1) ℕ).PerronFrobeniusLevels r p u w) : p (r 0) = 2 := by
  have h1 := h.right 0
  rw [Finset.sum_filter, Fin.sum_univ_one] at h1
  exact (mul_right_cancel₀ (h.wpos 0).ne' (by simpa using h1)).symm

-- The powers of the matrix with the single entry two do not grow polynomially.
example : ¬ ∃ C d : ℕ, ∀ (m : ℕ) (x y : Fin 1),
    ((!![2] : Matrix (Fin 1) (Fin 1) ℕ) ^ m) x y ≤ C * (m + 1) ^ d := by
  obtain ⟨r, p, u, w, h⟩ := exists_perronFrobeniusLevels (!![2] : Matrix (Fin 1) (Fin 1) ℕ)
  rw [h.exists_pow_apply_le_iff]
  intro hle
  have h2 := hle 0
  rw [factor_two h] at h2
  norm_num at h2

-- Only finitely many spectral radii of integer matrices of size two are at most ten.
example : {s | s ≤ 10 ∧ ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
    spectralRadius ℂ (A.map (Int.cast : ℤ → ℂ)) = s}.Finite :=
  (finite_setOf_spectralRadius_le 2 10).subset fun _ ⟨hs, A, hA⟩ => ⟨hs, 2, le_rfl, A, hA⟩

end MathlibExtTest.LinearAlgebra.Matrix.PerronFrobeniusLevels
