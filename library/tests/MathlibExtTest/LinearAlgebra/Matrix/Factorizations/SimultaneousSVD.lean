/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Factorizations.SimultaneousSVD
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.Factorizations.SimultaneousSVD

private abbrev Rect := Matrix (Fin 2) (Fin 3) ℂ
private abbrev Form {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :=
  ∃ (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ),
    (U.valᴴ * A * V.val).IsRealRectDiagonal ∧ (U.valᴴ * B * V.val).IsRealRectDiagonal

-- Distinct rectangular rank-deficient matrices before the common change of basis: their
-- nonzero entries are in positions (0,1) and (1,2), not on the rectangular diagonal.
private def A : Rect := vecMulVec ![1, 0] ![0, 1, 0]
private def B : Rect := vecMulVec ![0, 1] ![0, 0, -1]

example : A.rank ≤ 1 ∧ B.rank ≤ 1 ∧ Form A B := by
  refine ⟨rank_vecMulVec_le _ _, rank_vecMulVec_le _ _,
    (exists_simultaneous_signed_svd_iff A B).mpr ?_⟩
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, A, B, vecMulVec]

-- One Hermitian cross-product does not suffice. The left cross-product vanishes, but the
-- right one has a nonzero (1,0)-entry and a zero (0,1)-entry.
private def C : Rect := vecMulVec ![1, 0] ![1, 0, 0]

example : A * Cᴴ = 0 ∧ ¬ Form A C := by
  constructor
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, A, C, vecMulVec, conjTranspose_apply]
  · intro f
    have h := ((exists_simultaneous_signed_svd_iff A C).mp f).2.eq
    have e := congrFun (congrFun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, C, vecMulVec, conjTranspose_apply] at e

-- Real entries, not merely complex diagonal entries: a relative phase of i is an obstruction
-- even in size one. A relative sign, on the other hand, is allowed.
example : let I₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    Form I₁ (-I₁) ∧ ¬ Form I₁ (Complex.I • I₁) := by
  intro I₁; constructor
  · apply (exists_simultaneous_signed_svd_iff ..).mpr
    simp [I₁, IsHermitian]
  · intro f; have h := ((exists_simultaneous_signed_svd_iff ..).mp f).2.eq
    have e := congrFun (congrFun h 0) 0
    have im := congrArg Complex.im e
    norm_num [I₁, conjTranspose_apply] at im

end MathlibExtTest.LinearAlgebra.Matrix.Factorizations.SimultaneousSVD
