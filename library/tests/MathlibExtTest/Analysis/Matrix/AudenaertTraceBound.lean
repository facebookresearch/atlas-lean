/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.AudenaertTraceBound
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace AudenaertTraceBoundTest

private abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def P : Two := !![1, 0; 0, 0]
private noncomputable def Q : Two := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

-- Noncommuting rank-one projections: the fractional-power product at the midpoint
-- has trace 1/2. In particular, the bound gives a trace-norm separation of at least one.
example : P * Q ≠ Q * P ∧ (P ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ)).trace = 1 / 2 ∧
    1 ≤ (CFC.abs (P - Q)).trace := by
  have pHerm : Pᴴ = P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have qHerm : Qᴴ = Q := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  have pp : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have qq : Q * Q = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hp : P.PosSemidef := by simpa only [pHerm, pp] using posSemidef_self_mul_conjTranspose P
  have hq : Q.PosSemidef := by simpa only [qHerm, qq] using posSemidef_self_mul_conjTranspose Q
  have rootP : P ^ (1 / 2 : ℝ) = P := by rw [← CFC.sqrt_eq_rpow, CFC.sqrt_unique pp hp.nonneg]
  have rootQ : Q ^ (1 / 2 : ℝ) = Q := by rw [← CFC.sqrt_eq_rpow, CFC.sqrt_unique qq hq.nonneg]
  have prod : (P * Q).trace = 1 / 2 := by
    norm_num [P, Q, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, by rwa [rootP, rootQ], ?_⟩
  · intro h
    have h' := congrArg (fun A : Two ↦ A 0 1) h
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h'
  · have h := hp.audenaert_trace_bound hq (s := (1 / 2 : ℝ)) (by constructor <;> norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rootP, rootQ, prod, trace_sub, trace_add] at h
    have tp : P.trace = 1 := by norm_num [P, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have tq : Q.trace = 1 := by norm_num [Q, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [tp, tq] at h
    norm_num at h
    have h' : (1 : ℂ) + 1 ≤ 1 + (CFC.abs (P - Q)).trace := by
      simpa only [one_add_one_eq_two] using h
    exact le_of_add_le_add_left h'

-- The zero matrix has zero support but zeroth unital power one, so the two right-hand
-- sides for (0,I₂) actually differ: they are 0 and 4, respectively.
example :
    let f := fun x : ℝ ↦ if x = 0 then 0 else (1 : ℝ)
    (2 : ℂ) * (((0 : Two) ^ (0 : ℝ)) * 1).trace = 4 ∧
    (2 : ℂ) * (cfc f (0 : Two) * 1).trace = 0 ∧
    ((0 : Two) + 1 - CFC.abs (0 - (1 : Two))).trace ≤ 2 * (cfc f (0 : Two) * 1).trace := by
  intro f
  refine ⟨?_, ?_, (PosSemidef.zero.audenaert_trace_support_endpoints PosSemidef.one).1⟩
  · rw [CFC.rpow_zero 0 (le_refl _)]
    norm_num
  · simp [f]

end AudenaertTraceBoundTest
