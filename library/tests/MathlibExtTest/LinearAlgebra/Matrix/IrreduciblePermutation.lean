/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.IrreduciblePermutation

open MetaMathlibExt.Matrix

-- A single index admits no split into two nonempty contiguous blocks.
example (A : Matrix (Fin 1) (Fin 1) ℂ) : IsSupportIrreducible A := by
  apply (isSupportIrreducible_iff_no_permuted_zero_lower_block (by decide) A).mpr
  rintro ⟨_, k, hk, hkn, _⟩
  omega

-- A three-cycle (not its own inverse) puts the sole off-diagonal entry above the split.
example : ¬ IsSupportIrreducible
    (fun i j : Fin 3 => if i = 2 ∧ j = 1 then (1 : ℝ) else 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = 2 ∧ j = 1 then 1 else 0
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  intro h
  apply (isSupportIrreducible_iff_no_permuted_zero_lower_block (by decide) A).mp h
  refine ⟨σ, 1, by decide, by decide, fun i j _ hj => ?_⟩
  have ej : j = 0 := Fin.ext (by omega)
  subst j
  rw [Matrix.transpose_permMatrix]
  change (σ.toPEquiv.toMatrix * A * σ.symm.toPEquiv.toMatrix : Matrix (Fin 3) (Fin 3) ℝ)
    i 0 = 0
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  change A (σ i) (σ 0) = 0
  have hσ : σ 0 = 2 := by decide
  simp [A, hσ]
