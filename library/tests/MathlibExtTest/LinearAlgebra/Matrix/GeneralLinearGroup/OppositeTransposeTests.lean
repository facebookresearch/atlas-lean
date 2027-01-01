/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.OppositeTranspose
import Mathlib.Tactic.NormNum

/-! # Clients of opposite transpose on finite general linear groups -/

open Matrix Matrix.GeneralLinearGroup MulOpposite

namespace OppositeTransposeTest

example {R : Type*} [Ring R] :
    (elementarySubgroup (Fin 0) R).op.map opTransposeMulEquiv.toMonoidHom =
      elementarySubgroup (Fin 0) Rᵐᵒᵖ :=
  elementarySubgroup_op_map_opTransposeMulEquiv (Fin 0) R

example {R : Type*} [Ring R] (a : R)
    (hij : (0 : Fin 2) ≠ 1) :
    opTransposeMulEquiv (op (elementary 0 1 hij a)) = elementary 1 0 hij.symm (op a) :=
  opTransposeMulEquiv_elementary 0 1 hij a

private abbrev Coeff := Matrix (Fin 2) (Fin 2) ℤ

private def a : Coeff := Matrix.single 0 1 1
private def b : Coeff := Matrix.single 1 0 1

private def x : GL (Fin 3) Coeff := elementary 0 1 (by decide) a
private def y : GL (Fin 3) Coeff := elementary 1 2 (by decide) b

example : opTransposeMulEquiv (op (x * y)) ∈ elementarySubgroup (Fin 3) Coeffᵐᵒᵖ := by
  rw [← elementarySubgroup_op_map_opTransposeMulEquiv (Fin 3) Coeff]
  apply Subgroup.mem_map.mpr
  refine ⟨op (x * y), Subgroup.mem_op.mpr ?_, rfl⟩
  exact (elementarySubgroup (Fin 3) Coeff).mul_mem
    (elementary_mem_elementarySubgroup 0 1 (by decide) a)
    (elementary_mem_elementarySubgroup 1 2 (by decide) b)

/-- Reading a concrete product in the opposite ring preserves the order of the original
coefficient product; reversing the two original coefficients would give the wrong entry. -/
example : ((opTransposeMulEquiv (op (x * y))).val 2 0).unop 0 0 = 1 ∧ (b * a) 0 0 = 0 := by
  constructor
  · rw [opTransposeMulEquiv_apply_entry, unop_op]
    change (((1 + Matrix.single 0 1 a) * (1 + Matrix.single 1 2 b) :
      Matrix (Fin 3) (Fin 3) Coeff) 0 2) 0 0 = 1
    norm_num [a, b, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.single]
  · norm_num [a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]

end OppositeTransposeTest
