/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CubicHadamardTao
import Mathlib.Tactic.FinCases

/-! # Tests of the order-six cubic Hadamard classification -/

open Matrix

private noncomputable abbrev ζ := Complex.exp (2 * Real.pi * Complex.I / 3)

-- Simultaneously exchanging the fourth and sixth rows and columns of the matrix
-- displayed in Tao, §2, p. 3 of arXiv:math/0306134v2, gives the page's exact ordering.
example : let E : Matrix (Fin 6) (Fin 6) ℕ :=
    !![0,0,0,0,0,0; 0,0,1,1,2,2; 0,1,0,2,2,1; 0,1,2,0,1,2; 0,2,2,1,0,1; 0,2,1,2,1,0]
    ∀ i j, taoCubicMatrix i j = ζ ^ E (Equiv.swap 3 5 i) (Equiv.swap 3 5 j) := by
  intro E i j; fin_cases i <;> fin_cases j <;> rfl

-- Independent row and column permutations and nonconstant phases; the resulting matrix
-- need not be dephased. This exercises the converse, not just orthogonality of the table.
example : let H : Matrix (Fin 6) (Fin 6) ℂ := fun i j ↦
    taoCubicMatrix i 2 * taoCubicMatrix 1 j *
      taoCubicMatrix (Equiv.swap 0 2 i) (Equiv.swap 1 4 j)
    H.IsHadamard ∧ (∀ i j, H i j ^ 3 = 1) := by
  intro H
  apply (isHadamard_cubic_iff_equivalent_tao H).mpr
  exact ⟨_, _, _, _, fun i ↦ taoCubicMatrix_spec.2 i 2, taoCubicMatrix_spec.2 1, fun _ _ ↦ rfl⟩

-- Multiplying by -1 still gives complex Hadamard, but is not a *cubic* rephasing:
-- the (0,0) entry of the resulting matrix is -1 and therefore fails the cube condition.
example : (-taoCubicMatrix).IsHadamard ∧ ¬ (∀ i j, (-taoCubicMatrix) i j ^ 3 = 1) := by
  refine ⟨taoCubicMatrix_spec.1.neg, fun h ↦ ?_⟩
  have e := h 0 0
  change (-(ζ ^ 0)) ^ 3 = (1 : ℂ) at e
  norm_num at e

-- Cubic entries alone do not imply equivalence to Tao: the all-ones matrix has
-- identical rows, so its off-diagonal row inner products are six rather than zero.
example : ¬ ∃ (ρ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ), (∀ i, u i ^ 3 = 1) ∧
    (∀ j, v j ^ 3 = 1) ∧ ∀ i j, (1 : ℂ) = u i * v j * taoCubicMatrix (ρ i) (τ j) := by
  intro e
  let H : Matrix (Fin 6) (Fin 6) ℂ := of fun _ _ ↦ 1
  have hh := ((isHadamard_cubic_iff_equivalent_tao H).mpr e).1.mul_conjTranspose
  have h := congrArg (fun Q : Matrix (Fin 6) (Fin 6) ℂ ↦ Q 0 1) hh
  norm_num [Matrix.mul_apply, H, Finset.sum_const, Matrix.one_apply] at h
