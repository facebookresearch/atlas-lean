/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NilpotentCharpolyJacobianRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the rank of the characteristic-coefficient derivative -/

open Matrix Module
open scoped Matrix.Norms.Elementwise

namespace CharpolyJacobianRankTest

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private noncomputable def coeffJac {n : ℕ} (A : Mat n) :=
  fderiv ℝ (fun M : Mat n ↦ fun i : Fin n ↦ M.charpoly.coeff i) A

-- At the zero matrix every first-order variation except the trace coordinate vanishes.
example {n : ℕ} [NeZero n] : finrank ℝ (coeffJac (0 : Mat n)).toLinearMap.range = 1 := by
  rw [coeffJac, Matrix.finrank_range_fderiv_charpoly_coeff_of_isNilpotent 0 IsNilpotent.zero,
    nilpotencyClass_zero]

-- A single 3-chain and a trivial block: rank three in order four, not the matrix rank two.
private def N : Mat 4 := Matrix.single 0 1 1 + Matrix.single 1 2 1

private lemma square : N ^ 2 = Matrix.single 0 2 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, pow_two, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]

private lemma cube : N ^ 3 = 0 := by
  rw [show 3 = 2 + 1 by rfl, pow_succ, square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]

example : finrank ℝ (coeffJac N).toLinearMap.range = 3 := by
  rw [coeffJac, Matrix.finrank_range_fderiv_charpoly_coeff_of_isNilpotent N ⟨3, cube⟩]
  refine nilpotencyClass_eq_succ_iff.mpr ⟨cube, ?_⟩
  intro he
  have h := congrArg (fun A : Mat 4 ↦ A 0 2) (square.symm.trans he)
  norm_num [Matrix.single_apply] at h

-- Reverse the length-two path by perturbing entry (2,0). Only the linear coefficient
-- responds to first order, with sign minus; this direction lies outside the support of N.
example : coeffJac N (Matrix.single 2 0 1) = ![0, -1, 0, 0] := by
  funext i
  rw [coeffJac, Matrix.fderiv_charpoly_coeff_apply_of_isNilpotent N _ ⟨3, cube⟩ i]
  fin_cases i
  · change -(N ^ 3 * _).trace = 0
    rw [cube, Matrix.zero_mul, Matrix.trace_zero, neg_zero]
  · change -(N ^ 2 * _).trace = -1
    rw [square, Matrix.single_mul_single_same]
    norm_num
  · change -(N ^ 1 * _).trace = 0
    norm_num [N, Matrix.trace_mul_single, Matrix.single_apply]
  · change -(N ^ 0 * _).trace = 0
    norm_num [Matrix.trace_mul_single, Matrix.one_apply]

-- In order three the same chain fills the space, so the Jacobian has full rank.
private def J : Mat 3 := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

-- An independent calculation on a whole line: the returning edge supplies the constant term.
example (s x : ℝ) : (J + s • Matrix.single 2 0 (1 : ℝ)).charpoly.eval x = x ^ 3 - s := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  norm_num [J, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.single_apply]
  ring

example : finrank ℝ (coeffJac J).toLinearMap.range = 3 := by
  have hc : J ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  rw [coeffJac, Matrix.finrank_range_fderiv_charpoly_coeff_of_isNilpotent J ⟨3, hc⟩]
  refine nilpotencyClass_eq_succ_iff.mpr ⟨hc, fun h ↦ ?_⟩
  have he := congrArg (fun A : Mat 3 ↦ A 0 2) h
  norm_num [J, pow_two, Matrix.mul_apply, Fin.sum_univ_three] at he

end CharpolyJacobianRankTest
