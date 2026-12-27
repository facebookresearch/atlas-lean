/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ThompsonTriangle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

-- Two singular matrices supported on the same row. In the right-modulus convention,
-- dropping both unitaries would give a difference of determinant -24/5, not a PSD matrix.
example :
    let A : M := diagonal ![3, 0]
    let B : M := !![0, 4; 0, 0]
    (¬ CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B) ∧
      ∃ U V : unitaryGroup (Fin 2) ℂ, CFC.abs (A + B) ≤
        (U : M) * CFC.abs A * (U : M)ᴴ + (V : M) * CFC.abs B * (V : M)ᴴ := by
  intro A B
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let D : M := diagonal ![0, 4]
  have hD : D.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have absB : CFC.abs B = D := by
    apply CFC.sqrt_unique _ hD.nonneg; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, B, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, star_eq_conjTranspose,
        conjTranspose_apply, map_ofNat]
  let G : M := (A + B)ᴴ * (A + B)
  have gp := posSemidef_conjTranspose_mul_self (A + B)
  have val : G = !![9, 12; 12, 16] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [G, A, B, Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply,
        Fin.sum_univ_two, diagonal_apply, map_ofNat]
  have absC : CFC.abs (A + B) = (1 / 5 : ℂ) • G := by
    have hc : (0 : ℂ) ≤ 1 / 5 := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    apply CFC.sqrt_unique _ (gp.smul hc).nonneg
    change ((1 / 5 : ℂ) • G) * ((1 / 5 : ℂ) • G) = G
    rw [val]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
  refine ⟨?_, abs_add_le_unitary_conjugates A B⟩
  rw [absC, absB, CFC.abs_of_nonneg _ hA.nonneg, Matrix.le_iff, val]
  intro h
  have e : (A + D - (1 / 5 : ℂ) • !![9, 12; 12, 16]).det = ((-24 / 5 : ℝ) : ℂ) := by
    norm_num [A, D, det_fin_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply]
  have det := h.det_nonneg; rw [e, Complex.zero_le_real] at det; norm_num at det

-- For positive semidefinite summands the untwisted inequality is exactly an equality.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : CFC.abs (A + B) = CFC.abs A + CFC.abs B := by
  rw [CFC.abs_of_nonneg _ (hA.add hB).nonneg, CFC.abs_of_nonneg _ hA.nonneg,
    CFC.abs_of_nonneg _ hB.nonneg]
