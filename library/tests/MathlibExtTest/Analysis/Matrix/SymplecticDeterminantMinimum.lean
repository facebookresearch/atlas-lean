/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SymplecticDeterminantMinimum
import Mathlib.Algebra.Order.Star.Real

open Matrix Finset

namespace SymplecticDeterminantMinimumTest

private abbrev V := Fin 3 ⊕ Fin 3
private abbrev W := Fin 2 ⊕ Fin 2
private noncomputable def d : Fin 3 → ℝ := ![2, 3, 7]
private noncomputable def A : Matrix V V ℝ := diagonal (Sum.elim d d)

private lemma pos : A.PosDef := by
  apply posDef_diagonal_iff.mpr
  rintro (i | i) <;> fin_cases i <;> norm_num [d]

private lemma ordered : Monotone d := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [d] at *

-- Two pairs must contribute, not just the least pair. Directly compressing to the last
-- two coordinate pairs gives a feasible competitor with determinant 3²·7² = 441.
example :
    let costs := {r : ℝ | ∃ X : Matrix V W ℝ, Xᵀ * J (Fin 3) ℝ * X = J (Fin 2) ℝ ∧
      (Xᵀ * A * X).det = r}
    IsLeast costs 36 ∧ 441 ∈ costs := by
  intro costs
  have h := pos.isLeast_det_of_symplectic_diagonalization (by decide : 2 ≤ 3) 1 d ordered (by simp [A])
  have hval : (∏ i : Fin 2, d (i.castLE (by decide)) ^ 2) = 36 := by
    norm_num [d, Fin.prod_univ_two]
  rw [hval] at h
  let e : W → V := Sum.map Fin.succ Fin.succ
  let Y := (1 : Matrix V V ℝ).submatrix id e
  have compr (B : Matrix V V ℝ) : Yᵀ * B * Y = B.submatrix e e := by
    have h' : Yᵀ * B * Y = ((1 : Matrix V V ℝ)ᵀ * B * 1).submatrix e e := by
      rw [submatrix_mul _ _ _ id _ Function.bijective_id,
        submatrix_mul _ _ _ id _ Function.bijective_id]
      rfl
    simpa using h'
  refine ⟨h.2, Y, ?_, ?_⟩
  · rw [compr]
    ext i j
    cases i <;> cases j <;> simp [e, J, submatrix_apply, Matrix.one_apply]
  · rw [compr, A, submatrix_diagonal _ _ (Sum.map_injective.mpr ⟨Fin.succ_injective _,
      Fin.succ_injective _⟩), det_diagonal, Fintype.prod_sum_type]
    norm_num [Fin.prod_univ_two, e, d, Function.comp_def]

-- The theorem covers a zero-column frame by the empty determinant and empty product.
example {n : ℕ} {B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hB : B.PosDef)
    (S : symplecticGroup (Fin n) ℝ) (s : Fin n → ℝ) (hs : Monotone s)
    (hS : S.valᵀ * B * S.val = diagonal (Sum.elim s s)) :
    IsLeast {r : ℝ | ∃ X : Matrix (Fin n ⊕ Fin n) (Fin 0 ⊕ Fin 0) ℝ,
      Xᵀ * J (Fin n) ℝ * X = J (Fin 0) ℝ ∧ (Xᵀ * B * X).det = r} 1 := by
  simpa only [Fin.prod_univ_zero] using
    (hB.isLeast_det_of_symplectic_diagonalization (Nat.zero_le n) S s hs hS).2

end SymplecticDeterminantMinimumTest
