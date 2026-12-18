/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CraigSakamoto
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.CraigSakamoto

-- For two rank-at-most-one positive semidefinite forms the determinant criterion reduces
-- exactly to orthogonality of their defining vectors; zero vectors need no exception.
example {n : Type*} [Fintype n] [DecidableEq n] (u v : n → ℝ) :
    let A := vecMulVec u u
    let B := vecMulVec v v
    (∀ s t : ℝ, (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det) ↔
      u ⬝ᵥ v = 0 := by
  intro A B
  have ha : A.IsSymm := transpose_vecMulVec u u
  have hb : B.IsSymm := transpose_vecMulVec v v
  rw [ha.det_sub_smul_factor_iff hb, show A * B = _ from vecMulVec_mul_vecMulVec u u v v,
    vecMulVec_eq_zero, smul_eq_zero]
  constructor
  · rintro (hu | h | hv)
    · simp [hu]
    · exact h
    · simp [hv]
  · exact fun h ↦ Or.inr (Or.inl h)

-- The first mixed moment tr(AB) vanishes for this pair, but it does not imply factorization.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (A * B).trace = 0 ∧
      ¬ (∀ s t : ℝ, (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det) := by
  intro A B
  have ha : A.IsSymm := IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hb : B.IsSymm := IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  constructor
  · norm_num [trace, Matrix.mul_apply, Fin.sum_univ_two, A, B]
  · rw [ha.det_sub_smul_factor_iff hb]; intro h
    have h' := congrFun (congrFun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B] at h'

-- Dropping symmetry invalidates the difficult implication: B is strictly upper triangular,
-- so it changes neither determinant, although A * B is nonzero.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    (∀ s t : ℝ, (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det) ∧
      A * B ≠ 0 := by
  intro A B
  constructor
  · intro s t; simp [det_fin_two, A, B]
  · intro h
    have h' := congrFun (congrFun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B] at h'

end MathlibExtTest.LinearAlgebra.Matrix.CraigSakamoto
