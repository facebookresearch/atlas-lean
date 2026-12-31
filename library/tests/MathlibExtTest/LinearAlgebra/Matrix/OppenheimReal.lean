/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OppenheimReal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for real Oppenheim's inequality

Checks the exact theorem signature of
`MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality` and
exercises strict positive definite, singular positive semidefinite (both
orders), and order-zero real cases.
-/

open Matrix
open scoped MatrixOrder Matrix

namespace OppenheimRealTests

local notation "A" => (!![(2 : ℝ), 1; 1, 2])
local notation "S" => (!![(1 : ℝ), 1; 1, 1])

private lemma rankOne_psd : PosSemidef S := by
  have h : S = vecMulVec (star ![(1 : ℝ), 1]) ![1, 1] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [vecMulVec]
  exact h ▸ posSemidef_vecMulVec_star_self _

private lemma spd_psd : PosSemidef A := by
  have h : A = 1 + S := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  exact h ▸ PosSemidef.one.add rankOne_psd

-- Exact signature check for the proved wanted declaration.
example {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    M.det * ∏ i, N i i ≤ (M ⊙ N).det :=
  MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality hM hN

-- Strict 2x2 real SPD instance: det(A) * prod diag(A) = 12 < 15 = det(A ⊙ A).
example : det A * ∏ i, A i i ≤ (A ⊙ A).det :=
  MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality
    spd_psd spd_psd

example : det A * ∏ i, A i i = 12 ∧ (A ⊙ A).det = 15 := by
  have hhad : A ⊙ A = !![(4 : ℝ), 1; 1, 4] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [hadamard_apply]
  rw [hhad]
  norm_num [det_fin_two, Fin.prod_univ_two]

-- Singular second factor: det(A) * prod diag(S) = 3 = det(A ⊙ S).
example : det A * ∏ i, S i i ≤ (A ⊙ S).det :=
  MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality
    spd_psd rankOne_psd

-- Singular first factor: det(S) * prod diag(A) = 0 ≤ 3 = det(S ⊙ A).
example : det S * ∏ i, A i i ≤ (S ⊙ A).det :=
  MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality
    rankOne_psd spd_psd

-- Order zero: 1 ≤ 1.
example (M N : Matrix (Fin 0) (Fin 0) ℝ) :
    M.det * ∏ i, N i i = 1 ∧ (M ⊙ N).det = 1 := by
  simp

end OppenheimRealTests
