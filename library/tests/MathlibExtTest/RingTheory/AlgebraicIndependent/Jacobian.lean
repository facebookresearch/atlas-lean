/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.AlgebraicIndependent.Basic
import MathlibExt.RingTheory.AlgebraicIndependent.Jacobian

set_option linter.privateModule false

open MvPolynomial

private noncomputable def sumAndProduct : RegularFunction ℤ (Fin 2) (Fin 2) :=
  ![X 0 + X 1, X 0 * X 1]

private theorem jacobian_at_zero_one :
    eval (R := ℤ) ![0, 1] sumAndProduct.Jacobian.det = -1 := by
  rw [RingHom.map_det, Matrix.det_fin_two]
  norm_num [sumAndProduct, RegularFunction.Jacobian_apply, pderiv_mul, Pi.single_apply, map_add]

private theorem sum_and_product_algebraically_independent : AlgebraicIndependent ℤ sumAndProduct := by
  apply AlgebraicIndependent.of_eval_jacobian_det_ne_zero sumAndProduct ![0, 1]
  rw [jacobian_at_zero_one]
  decide

private noncomputable def repeatedVariable : RegularFunction ℤ (Fin 2) (Fin 2) :=
  fun _ => X 0

private theorem repeated_variable_has_zero_jacobian : repeatedVariable.Jacobian.det = 0 := by
  apply Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide)
  rfl

private theorem repeated_variable_is_algebraically_dependent :
    ¬ AlgebraicIndependent ℤ repeatedVariable := by
  intro h
  exact (show (0 : Fin 2) ≠ 1 by decide) (h.injective rfl)
