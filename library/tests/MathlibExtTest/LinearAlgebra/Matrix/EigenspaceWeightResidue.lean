/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.EigenspaceWeightResidue
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A repeated eigenvalue with nontrivial residue

At zero the full characteristic polynomial has a double root, but the matrix obtained by
removing the first row and column has only a simple root. Explicit determinants give the
punctured limit without using an eigenvector identity.
-/

open Matrix Polynomial Filter
open scoped Topology

namespace RepeatedResidueExample

-- A rank-one Hermitian matrix with nonzero eigenvalue 25.
private def A : Matrix (Fin 3) (Fin 3) ℂ := !![9, 12, 0; 12, 16, 0; 0, 0, 0]

private lemma isHermitian_A : A.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A]

private lemma submatrix_zero : A.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove =
    diagonal ![16, 0] := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> rfl

private lemma charpoly_A : A.charpoly = X ^ 2 * (X - C 25) := by
  rw [Matrix.charpoly, det_fin_three]
  norm_num [charmatrix_apply, diagonal_apply, A, C_ofNat]
  ring

private lemma charpoly_submatrix_zero :
    (A.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).charpoly = X * (X - C 16) := by
  rw [submatrix_zero, Matrix.charpoly, det_fin_two]
  norm_num [charmatrix_apply, diagonal_apply]
  ring

private lemma rootMultiplicity_zero : A.charpoly.rootMultiplicity 0 = 2 := by
  have h : ¬ (X - C (25 : ℂ)).IsRoot 0 := by norm_num [IsRoot]
  have hm := rootMultiplicity_mul_X_sub_C_pow (a := (0 : ℂ)) (n := 2) (X_sub_C_ne_zero 25)
  simpa [charpoly_A, mul_comm, rootMultiplicity_eq_zero h] using hm

private lemma tendsto_zero :
    Tendsto (fun z : ℂ =>
      z * (A.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).charpoly.eval z /
        A.charpoly.eval z) (𝓝[≠] 0) (𝓝 (16 / 25 : ℂ)) := by
  have hid : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn := hid.sub (tendsto_const_nhds (x := (16 : ℂ)))
  have hd := hid.sub (tendsto_const_nhds (x := (25 : ℂ)))
  have ht := hn.div hd (by norm_num : (0 : ℂ) - 25 ≠ 0)
  have hlim : Tendsto (fun z : ℂ => (z - 16) / (z - 25)) (𝓝[≠] 0) (𝓝 (16 / 25)) := by
    simpa [Pi.div_def] using ht
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  simp only [charpoly_A, charpoly_submatrix_zero, eval_mul, eval_pow, eval_X, eval_sub, eval_C]
  rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 hz')]

-- At the double zero eigenvalue, recover a nontrivial sum without choosing the basis of its
-- two-dimensional eigenspace. Substituting zero into either characteristic polynomial gives zero.
example : A.charpoly.rootMultiplicity 0 = 2 ∧
    (∑ k with isHermitian_A.eigenvalues k = 0,
      (Complex.normSq (isHermitian_A.eigenvectorBasis k 0) : ℂ)) = 16 / 25 := by
  refine ⟨rootMultiplicity_zero, tendsto_nhds_unique ?_ tendsto_zero⟩
  simpa using isHermitian_A.tendsto_principal_minor_eigenspace_weight 0 0

-- A removable pole can have weight zero even at a genuine repeated eigenvalue: deleting
-- the third coordinate from diag(0,0,25) leaves both zero eigenvalues in the minor.
private def D : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 0, 25]
private lemma hD : D.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, conjTranspose_apply, diagonal_apply]

example : (∑ k with hD.eigenvalues k = 0, (Complex.normSq (hD.eigenvectorBasis k 2) : ℂ)) = 0 := by
  have hM : D.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = diagonal ![0, (0 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpol : D.charpoly = X^2 * (X - C 25) := by
    simp [D, charpoly_diagonal, Fin.prod_univ_succ]; ring
  have hminor : (D.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).charpoly = X^2 := by
    simp [hM, charpoly_diagonal, Fin.prod_univ_succ, pow_two]
  apply tendsto_nhds_unique (hD.tendsto_principal_minor_eigenspace_weight 2 0)
  have hh : ContinuousAt (fun z : ℂ => z / (z - 25)) 0 := by fun_prop (disch := norm_num)
  have hl : Tendsto (fun z : ℂ => z / (z - 25)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  simp only [Complex.ofReal_zero, sub_zero, hpol, hminor, eval_mul, eval_pow, eval_X, eval_sub,
    eval_C]
  rw [mul_comm z (z ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hn)]

end RepeatedResidueExample
