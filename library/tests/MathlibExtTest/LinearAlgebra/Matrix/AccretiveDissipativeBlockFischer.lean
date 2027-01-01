/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.AccretiveDissipativeBlockFischer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The ordinary Fischer bound can fail

In Lin's two-by-two example with parameter one, the determinant modulus is ten, while the
product of the moduli of the principal determinants is eight. A perturbation of one diagonal
entry also gives a noncommuting positive definite pair.
-/

open Complex Matrix
open scoped ComplexOrder
namespace Matrix.AccretiveDissipative.Examples

private abbrev F := Fin 2
private def B : Matrix F F ℂ := !![2, -1; -1, 2]
private def C : Matrix F F ℂ := !![2, 1; 1, 2]
private def A : Matrix F F ℂ := B + I • C
private lemma gram (v : F → ℂ) : (1 + vecMulVec v (star v)).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v)
private lemma bpd : B.PosDef := by
  have eq : B = 1 + vecMulVec ![1, -1] (star (![1, -1] : F → ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, vecMulVec, Matrix.one_apply]
  rw [eq]; exact gram _
private lemma cpd : C.PosDef := by
  have eq : C = 1 + vecMulVec ![1, 1] (star (![1, 1] : F → ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, vecMulVec, Matrix.one_apply]
  rw [eq]; exact gram _

private def e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
private def N := A.submatrix e e
private lemma detN : N.det = 10 * I := by
  rw [N, det_submatrix_equiv_self, Matrix.det_fin_two]
  norm_num [A, B, C, mul_add, add_mul, I_mul_I]; ring_nf; rw [I_sq]; ring
private lemma block1 : N.toBlocks₁₁.det = 2 + 2 * I := by
  rw [Matrix.det_fin_one]; change (2 : ℂ) + I * 2 = _; ring
private lemma block2 : N.toBlocks₂₂.det = 2 + 2 * I := by
  rw [Matrix.det_fin_one]; change (2 : ℂ) + I * 2 = _; ring
private lemma sizes : ‖N.det‖ = 10 ∧ ‖N.toBlocks₁₁.det‖ * ‖N.toBlocks₂₂.det‖ = 8 := by
  rw [detN, block1, block2, ← sq, Complex.sq_norm, Complex.normSq_apply]
  norm_num [norm_mul, Complex.norm_I]

example : ‖N.det‖ ≤ (Real.sqrt 2) ^ 2 * (‖N.toBlocks₁₁.det‖ * ‖N.toBlocks₂₂.det‖) := by
  have he : B.submatrix e e + I • C.submatrix e e = N := by ext i j; rfl
  have h := block_det_le (B.submatrix e e) (C.submatrix e e) (bpd.submatrix e.injective)
    (cpd.submatrix e.injective)
  simpa only [he, show min (1 + 1) (3 * min 1 1) = 2 by decide] using h
private lemma ordinary_fails : ¬‖N.det‖ ≤ ‖N.toBlocks₁₁.det‖ * ‖N.toBlocks₂₂.det‖ := by
  rw [sizes.1, sizes.2]; norm_num

-- A noncommuting pair is still admissible: increase just the first diagonal of B.
private def B' := B + diagonal (![1, 0] : F → ℂ)
example : B'.PosDef ∧ B' * C ≠ C * B' := by
  refine ⟨bpd.add_posSemidef (PosSemidef.diagonal (fun i ↦ ?_)), ?_⟩
  · fin_cases i <;> norm_num
  · intro he; have h := congrArg (fun M : Matrix F F ℂ ↦ M 0 1) he
    norm_num [B', B, C, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] at h

-- With block sizes 3 and 1 the smaller-block exponent is 3, not the total dimension 4.
example (P Q : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
    let T := P + I • Q
    ‖T.det‖ ≤ (Real.sqrt 2) ^ 3 * (‖T.toBlocks₁₁.det‖ * ‖T.toBlocks₂₂.det‖) :=
  block_det_le P Q hP hQ

end Matrix.AccretiveDissipative.Examples
