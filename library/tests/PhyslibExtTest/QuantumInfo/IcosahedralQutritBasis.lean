/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.IcosahedralQutritBasis
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FinCases

noncomputable section

open IcosahedralQutrit Matrix Complex Finset
open scoped Matrix

namespace IcosahedralExamples

-- On the first line (1,g,0), the amplitude matrix is a phase update in the upper 2×2 block.
example : let g := (Real.goldenRatio : ℂ)
    let t := ((-7 + (Real.sqrt 15 : ℂ) * I) / 8 - 1) / (1 + g ^ 2)
    vecToMat (basisKet 0).vec = (Real.sqrt 3 : ℂ)⁻¹ •
      !![1 + t, t * g, 0; t * g, 1 + t * g ^ 2, 0; 0, 0, 1] := by
  intro g t; ext i j; fin_cases i <;> fin_cases j <;>
    simp [basisKet, phaseGate, vecToMat, axisVector, t, g, Matrix.one_apply,
      div_eq_mul_inv] <;> ring

-- The Hilbert–Schmidt Gram matrix is the identity, not merely diagonal up to a common scale.
example : Matrix.of (fun i j : Fin 6 ↦ Braket.dot (basisKet i : Bra (Fin 3 × Fin 3))
    (basisKet j)) = (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j; exact (orthonormal_family i j).2.1.trans (orthonormal_family i j).2.2

/-- A normalized antisymmetric qutrit pair supported on $01$ and $10$. -/
private def sing : Ket (Fin 3 × Fin 3) where
  vec p := if p = (0, 1) then (Real.sqrt 2 : ℂ)⁻¹ else
    if p = (1, 0) then -(Real.sqrt 2 : ℂ)⁻¹ else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, inv_pow, Real.sq_sqrt]

-- A nonzero vector really is available in the complement. Its missing third Schmidt component
-- is visible on the marginal: the populations are 1 / 2, 1 / 2, 0 rather than 1/3, 1/3, 1/3.
example : vecToMat sing.vec ∈ orthogonalMatrices ∧
    (∀ k, Braket.dot (basisKet k : Bra (Fin 3 × Fin 3)) sing = 0) ∧
    (MState.pure sing).traceRight.m = diagonal ![(1 / 2 : ℂ), 1 / 2, 0] := by
  have hs : vecToMat sing.vec ∈ orthogonalMatrices := by
    apply (skew_complement.2 _).mpr; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [vecToMat, sing, Matrix.transpose_apply]
  refine ⟨hs, ?_, ?_⟩
  · intro k
    change ∀ j, ((vecToMat (basisKet j).vec)ᴴ * vecToMat sing.vec).trace = 0 at hs
    rw [← hs k]
    change (∑ u : Fin 3 × Fin 3, star ((basisKet k) u) * sing u) = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl
  · ext i j
    change (∑ k : Fin 3, sing (i, k) * star (sing (j, k))) = _
    fin_cases i <;> fin_cases j <;> norm_num [sing, Ket.apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

end IcosahedralExamples
