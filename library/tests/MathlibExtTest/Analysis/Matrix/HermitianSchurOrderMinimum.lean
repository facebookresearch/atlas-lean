/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HermitianSchurOrderMinimum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Order certificates for Hermitian Schur multipliers

The diagonal of the swap symbol vanishes, although its multiplier norm is one. The identity
is an optimal order bound. A negative diagonal symbol tests a zero row and a norm above one.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Matrix.HermitianSchur.Examples

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private lemma order_bound {X P : M} (hx : X.IsHermitian) (hp : (P + X).PosSemidef)
    (hm : (P - X).PosSemidef) : ‖multiplier X‖ ≤ ‖P.diag‖ :=
  (isLeast_diag_norm X hx).2 ⟨P, hp, hm, rfl⟩

private lemma diag_one : ‖(1 : M).diag‖ = 1 := by
  rw [← l2_opNorm_diagonal]; simp

private lemma diag_lower (X : M) : ‖X.diag‖ ≤ ‖multiplier X‖ := by
  have e := (multiplier X).le_opNorm (1 : M)
  change ‖X ⊙ 1‖ ≤ ‖multiplier X‖ * ‖(1 : M)‖ at e
  simpa only [hadamard_one, l2_opNorm_diagonal, norm_one, mul_one] using e

example : ‖multiplier (1 : M)‖ = 1 := by
  rw [← diag_one]; apply le_antisymm _ (diag_lower _)
  apply order_bound isHermitian_one (PosSemidef.one.add PosSemidef.one)
  rw [sub_self]; exact PosSemidef.zero

private def swap : M := !![0, 1; 1, 0]

private lemma sh : swap.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [swap, conjTranspose_apply]

private lemma bounds : ((1 : M) + swap).PosSemidef ∧ ((1 : M) - swap).PosSemidef := by
  let r : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
  let s : Matrix (Fin 1) (Fin 2) ℂ := !![1, -1]
  have a : rᴴ * r = 1 + swap := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [r, swap, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply]
  have b : sᴴ * s = 1 - swap := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [s, swap, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply]
  exact ⟨a ▸ posSemidef_conjTranspose_mul_self _, b ▸ posSemidef_conjTranspose_mul_self _⟩

private lemma swap_norm : ‖multiplier swap‖ = 1 := by
  apply le_antisymm ((order_bound sh bounds.1 bounds.2).trans_eq diag_one)
  have ss : swapᴴ * swap = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, conjTranspose_apply]
  have eq := congrArg norm ss; rw [l2_opNorm_conjTranspose_mul_self, norm_one] at eq
  have one : ‖swap‖ = 1 := by nlinarith [norm_nonneg swap]
  have e := (multiplier swap).le_opNorm swap
  change ‖swap ⊙ swap‖ ≤ ‖multiplier swap‖ * ‖swap‖ at e
  have id : swap ⊙ swap = swap := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [swap]
  simpa only [id, one, mul_one] using e

example : ‖multiplier swap‖ = ‖(1 : M).diag‖ ∧ ∃ A B : M, A.PosSemidef ∧ B.PosSemidef ∧
    swap = A - B ∧ ‖multiplier (A + B)‖ ≤ 1 :=
  ⟨swap_norm.trans diag_one.symm, (contractive_iff_positive_difference _ sh).mp swap_norm.le⟩

private def weight : Fin 2 → ℂ := ![0, 2]
private def P : M := diagonal weight

example : ‖multiplier (-P)‖ = 2 := by
  have h : P.PosSemidef := by
    apply PosSemidef.diagonal; intro i; fin_cases i <;> norm_num [weight, Complex.le_def]
  have val : ‖P.diag‖ = 2 := by
    rw [P, diag_diagonal]; apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr; intro i
      fin_cases i <;> norm_num [weight]
    · exact (show ‖weight 1‖ = 2 by norm_num [weight]) ▸ norm_le_pi_norm (f := weight) 1
  have low := diag_lower (-P); rw [diag_neg, norm_neg, val] at low
  refine le_antisymm ((order_bound h.1.neg ?_ ?_).trans_eq val) low
  · simp [PosSemidef.zero]
  · simpa only [sub_neg_eq_add] using h.add h

end Matrix.HermitianSchur.Examples
