/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGScalarTensorModule

/-! A degree-one action across a degree-one scalar reverses the sign. -/

open CategoryTheory CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (K : Cochains k) (M : RightModule k C)
    (x y : Cᵒᵖ) (a : DGHom k 1 x y) (m : K.X 1) (v : (M.toEnrichedFunctor.obj x).X 0) :
    let T := scalar_tensor_dg_module k C K M
    (T.valueIso y).hom.f 2 (((T.module.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v 1 2 rfl)
      ((T.valueIso x).inv.f 1 (tensorElement K _ (add_zero 1) m v))) =
      -tensorElement K (M.toEnrichedFunctor.obj y) (i := 1) (j := 1) (r := 2) rfl m
        ((M.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v 0 1 rfl v) := by
  intro T
  simpa only [one_mul, Int.negOnePow_one, Units.neg_smul, one_smul] using!
    T.action x y 1 1 0 1 2 (add_zero 1) rfl a m v
