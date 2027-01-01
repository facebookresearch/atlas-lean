/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Actions

/-!
# Odd actions on diagonal and free coefficients
-/

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)
  (D : EnvelopingModuleModel (diagonal (algebraCategory A)))

example (a b : A.X.X 1) (z : (value (point A) D.module).X 1) :
    ((diagonalIso (point A) D).hom.f 3).hom
        (leftAct (point A) D.module a (rightAct (point A) D.module z b rfl) rfl) =
      multiplyHomogeneous A a
        (multiplyHomogeneous A (((diagonalIso (point A) D).hom.f 1).hom z) b rfl) rfl := by
  rw [diagonal_left_mul, diagonal_right_mul]

variable {C : Type u} [DGCategory k C] (x : C)

example (a b : DGHom k 1 x x) :
    rightAct x (freeModule k x)
        (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) (dgId k x) b (zero_add 1)) a rfl =
      -dgTensorHom k (X := (op x, x)) (Y := (op x, x)) a b rfl := by
  rw [free_right x _ _ _ _ _ (zero_add 1), dgId_dgComp k a, one_mul,
    Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

example (a b : DGHom k 1 x x) :
    leftAct x (freeModule k x) b
        (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) a (dgId k x) (add_zero 1)) rfl =
      -dgTensorHom k (X := (op x, x)) (Y := (op x, x)) a b rfl := by
  rw [free_left x _ _ _ _ _ (add_zero 1), dgComp_dgId k b, one_mul,
    Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
